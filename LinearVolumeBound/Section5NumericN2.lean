module

public import LinearVolumeBound.Section5Interior
public import LinearVolumeBound.Section5NumericCore

/-!
# 第 5 节边界文件的数值引理（原稿第 385 至 392 行）

`Section5Boundary.lean` 里根的表、$\lvert\cot\rvert<2$、二阶 Taylor 余项与 $M<1.027$ 要用的引理。
陈述里只出现 `Real.cos`、`Real.sin`、`Real.arccos`、`Real.arcsin`、`lobachevsky`、`GFn`、`s0Of`、`t0Of`、
`aConst` 与有理数，不依赖 `Section5Boundary.lean` 的定义。

求值方法：$\cos x$ 用 $\cos x=1-2\sin^2(x/2)$ 加 Mathlib 的 `Real.sin_bound`；$x$ 接近 $\pi/2$ 时改用
$\cos x=-\sin(x-\pi/2)$。$\Lambda$ 在有理点用 `LobachevskyEval.lean` 的部分和与余项界，
$\log(2\theta)$ 先乘 $2^k$ 让级数自变量接近 $1$。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set

/-! ### 一元二阶 Taylor 余项 -/

/-- $[0,1]$ 上 $\lvert\psi''\rvert\le K$ 时 $\lvert\psi(1)-\psi(0)-\psi'(0)\rvert\le K/2$。 -/
theorem s5n2_taylor_unit {ψ ψ' ψ'' : ℝ → ℝ} {K : ℝ}
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' x) x)
    (hd2 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' x) x)
    (hK : ∀ x ∈ Icc (0 : ℝ) 1, |ψ'' x| ≤ K) :
    |ψ 1 - ψ 0 - ψ' 0| ≤ K / 2 := by
  have hc1 : ContinuousOn ψ' (Icc 0 1) := fun x hx => (hd2 x hx).continuousAt.continuousWithinAt
  have hc0 : ContinuousOn ψ (Icc 0 1) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hid : ∀ y : ℝ, HasDerivAt (fun y : ℝ => K * y) K y := fun y =>
    ((hasDerivAt_id y).const_mul K).congr_deriv (by simp)
  have hsq : ∀ y : ℝ, HasDerivAt (fun y : ℝ => K * (y * y) / 2) (K * y) y := fun y =>
    ((((hasDerivAt_id y).mul (hasDerivAt_id y)).const_mul K).div_const 2).congr_deriv
      (by simp; ring)
  -- $\lvert\psi'(x)-\psi'(0)\rvert\le Kx$
  have hg : ∀ x ∈ Icc (0 : ℝ) 1, |ψ' x - ψ' 0| ≤ K * x := by
    intro x hx
    have sub : Icc 0 x ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hx.2
    have mem : ∀ y ∈ Ioo 0 x, y ∈ Icc (0 : ℝ) 1 := fun y hy => sub (Ioo_subset_Icc_self hy)
    have up := s5b_le_of_hasDerivAt_nonpos (f := fun y => ψ' y - K * y)
      (f' := fun y => ψ'' y - K) hx.1
      ((hc1.mono sub).sub (continuous_const.mul continuous_id).continuousOn)
      (fun y hy => (hd2 y (mem y hy)).sub (hid y))
      (fun y hy => by have := (abs_le.mp (hK y (mem y hy))).2; linarith)
    have lo := s5b_le_of_hasDerivAt_nonneg (f := fun y => ψ' y + K * y)
      (f' := fun y => ψ'' y + K) hx.1
      ((hc1.mono sub).add (continuous_const.mul continuous_id).continuousOn)
      (fun y hy => (hd2 y (mem y hy)).add (hid y))
      (fun y hy => by have := (abs_le.mp (hK y (mem y hy))).1; linarith)
    simp only [mul_zero, sub_zero, add_zero] at up lo
    rw [abs_le]
    constructor <;> linarith
  have mem01 : ∀ y ∈ Ioo (0 : ℝ) 1, y ∈ Icc (0 : ℝ) 1 := fun y hy => Ioo_subset_Icc_self hy
  have hlin : ∀ y : ℝ, HasDerivAt (fun y : ℝ => ψ' 0 * y) (ψ' 0) y := fun y =>
    ((hasDerivAt_id y).const_mul (ψ' 0)).congr_deriv (by simp)
  have hcont : ContinuousOn (fun y : ℝ => ψ' 0 * y + K * (y * y) / 2) (Icc 0 1) := by
    fun_prop
  have up := s5b_le_of_hasDerivAt_nonpos (f := fun y => ψ y - (ψ' 0 * y + K * (y * y) / 2))
    (f' := fun y => ψ' y - (ψ' 0 + K * y)) zero_le_one (hc0.sub hcont)
    (fun y hy => (hd y (mem01 y hy)).sub ((hlin y).add (hsq y)))
    (fun y hy => by
      have := (abs_le.mp (hg y (mem01 y hy))).2
      linarith)
  have hcont' : ContinuousOn (fun y : ℝ => ψ' 0 * y - K * (y * y) / 2) (Icc 0 1) := by
    fun_prop
  have lo := s5b_le_of_hasDerivAt_nonneg (f := fun y => ψ y - (ψ' 0 * y - K * (y * y) / 2))
    (f' := fun y => ψ' y - (ψ' 0 - K * y)) zero_le_one (hc0.sub hcont')
    (fun y hy => (hd y (mem01 y hy)).sub ((hlin y).sub (hsq y)))
    (fun y hy => by
      have := (abs_le.mp (hg y (mem01 y hy))).1
      linarith)
  simp only [mul_zero, mul_one, zero_add, zero_sub, sub_neg_eq_add] at up lo
  rw [abs_le]
  constructor <;> linarith

/-- 一元二阶 Taylor 余项：$x_0,x_1$ 之间 $\lvert f''\rvert\le K$ 时
$\lvert f(x_1)-f(x_0)-f'(x_0)(x_1-x_0)\rvert\le K(x_1-x_0)^2/2$。 -/
theorem s5n2_taylor_two {f f' f'' : ℝ → ℝ} {x₀ x₁ K : ℝ}
    (hd : ∀ x ∈ uIcc x₀ x₁, HasDerivAt f (f' x) x)
    (hd2 : ∀ x ∈ uIcc x₀ x₁, HasDerivAt f' (f'' x) x)
    (hK : ∀ x ∈ uIcc x₀ x₁, |f'' x| ≤ K) :
    |f x₁ - f x₀ - f' x₀ * (x₁ - x₀)| ≤ K * (x₁ - x₀) ^ 2 / 2 := by
  have hmem : ∀ l ∈ Icc (0 : ℝ) 1, x₀ + l * (x₁ - x₀) ∈ uIcc x₀ x₁ := by
    intro l hl
    rw [Set.mem_uIcc]
    rcases le_total x₀ x₁ with h | h
    · left; constructor <;> nlinarith [hl.1, hl.2]
    · right; constructor <;> nlinarith [hl.1, hl.2]
  have hin : ∀ l : ℝ, HasDerivAt (fun l : ℝ => x₀ + l * (x₁ - x₀)) (x₁ - x₀) l := fun l =>
    (((hasDerivAt_id l).mul_const (x₁ - x₀)).const_add x₀).congr_deriv (by simp)
  have h := s5n2_taylor_unit (ψ := fun l => f (x₀ + l * (x₁ - x₀)))
    (ψ' := fun l => f' (x₀ + l * (x₁ - x₀)) * (x₁ - x₀))
    (ψ'' := fun l => f'' (x₀ + l * (x₁ - x₀)) * (x₁ - x₀) * (x₁ - x₀)) (K := K * (x₁ - x₀) ^ 2)
    (fun l hl => (hd _ (hmem l hl)).comp l (hin l))
    (fun l hl => ((hd2 _ (hmem l hl)).comp l (hin l)).mul_const (x₁ - x₀))
    (fun l hl => by
      rw [mul_assoc, abs_mul, show (x₁ - x₀) * (x₁ - x₀) = (x₁ - x₀) ^ 2 by ring,
        abs_of_nonneg (sq_nonneg (x₁ - x₀))]
      exact mul_le_mul_of_nonneg_right (hK _ (hmem l hl)) (sq_nonneg _))
  have e1 : x₀ + 1 * (x₁ - x₀) = x₁ := by ring
  have e0 : x₀ + 0 * (x₁ - x₀) = x₀ := by ring
  simp only [e1, e0] at h
  linarith [h]

/-- 一阶的中值不等式：$x_0,x_1$ 之间 $\lvert g'\rvert\le K$ 时 $\lvert g(x_1)-g(x_0)\rvert\le K\lvert x_1-x_0\rvert$。 -/
theorem s5n2_abs_sub_le {g g' : ℝ → ℝ} {x₀ x₁ K : ℝ}
    (hd : ∀ x ∈ uIcc x₀ x₁, HasDerivAt g (g' x) x) (hK : ∀ x ∈ uIcc x₀ x₁, |g' x| ≤ K) :
    |g x₁ - g x₀| ≤ K * |x₁ - x₀| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g') (C := K)
    (s := uIcc x₀ x₁) (fun x hx => (hd x hx).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hK x hx) (convex_uIcc x₀ x₁)
    left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using h

/-- $a,b$ 都在开区间 $(lo,hi)$ 内时，它们之间的点也在。 -/
theorem s5n2_mem_Ioo_of_uIcc {a b lo hi x : ℝ} (ha : a ∈ Ioo lo hi) (hb : b ∈ Ioo lo hi)
    (hx : x ∈ uIcc a b) : x ∈ Ioo lo hi := by
  rw [Set.mem_uIcc] at hx
  rcases hx with h | h
  · exact ⟨by linarith [ha.1, h.1], by linarith [hb.2, h.2]⟩
  · exact ⟨by linarith [hb.1, h.1], by linarith [ha.2, h.2]⟩

/-! ### 三角函数 -/

/-- $0\le x\le2$ 时，记 $y=x/2$：$1-2(y-y^3/6+y^5/100)^2\le\cos x\le1-2(y-y^3/6-y^5/100)^2$。 -/
theorem s5n2_cos_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2) :
    1 - 2 * (x / 2 - (x / 2) ^ 3 / 6 + (x / 2) ^ 5 / 100) ^ 2 ≤ Real.cos x ∧
      Real.cos x ≤ 1 - 2 * (x / 2 - (x / 2) ^ 3 / 6 - (x / 2) ^ 5 / 100) ^ 2 := by
  have hy0 : 0 ≤ x / 2 := by linarith
  have hy1 : x / 2 ≤ 1 := by linarith
  have hb := Real.sin_bound (x := x / 2) (by rw [abs_of_nonneg hy0]; exact hy1)
  rw [abs_of_nonneg hy0] at hb
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  have hc : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul, Real.cos_sq']
    ring_nf
  have h3 : (x / 2) ^ 3 ≤ x / 2 := pow_le_of_le_one hy0 hy1 (by norm_num)
  have h5 : (x / 2) ^ 5 ≤ x / 2 := pow_le_of_le_one hy0 hy1 (by norm_num)
  have hsl : 0 ≤ x / 2 - (x / 2) ^ 3 / 6 - (x / 2) ^ 5 / 100 := by linarith
  have hs0 : 0 ≤ Real.sin (x / 2) := by linarith
  have q1 := pow_le_pow_left₀ hsl
    (show x / 2 - (x / 2) ^ 3 / 6 - (x / 2) ^ 5 / 100 ≤ Real.sin (x / 2) by linarith) 2
  have q2 := pow_le_pow_left₀ hs0
    (show Real.sin (x / 2) ≤ x / 2 - (x / 2) ^ 3 / 6 + (x / 2) ^ 5 / 100 by linarith) 2
  rw [hc]
  constructor <;> linarith

/-- $\pi/6\le x\le5\pi/6$ 时 $\lvert\cot x\rvert<2$：此时 $\sin x\ge1/2$，$\lvert\cos x\rvert<1$。 -/
theorem s5n2_abs_cot_lt_two {x : ℝ} (h1 : π / 6 ≤ x) (h2 : x ≤ 5 * π / 6) :
    |Real.cot x| < 2 := by
  have hp := Real.pi_pos
  have hs : 1 / 2 ≤ Real.sin x := by
    rcases le_total x (π / 2) with hx | hx
    · have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := x) (by linarith) hx h1
      rwa [Real.sin_pi_div_six] at h
    · rw [← Real.sin_pi_sub x]
      have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := π - x)
        (by linarith) (by linarith) (by linarith)
      rwa [Real.sin_pi_div_six] at h
  have hspos : 0 < Real.sin x := by linarith
  have hpy := Real.sin_sq_add_cos_sq x
  rw [Real.cot_eq_cos_div_sin, abs_div, abs_of_pos hspos, div_lt_iff₀ hspos]
  have hc : |Real.cos x| ^ 2 = Real.cos x ^ 2 := sq_abs _
  nlinarith [abs_nonneg (Real.cos x)]

/-- 由 $\cos x_2<c<\cos x_1$ 反推 $\arccos c\in(x_1,x_2)$，$0\le x_1\le x_2\le\pi$。 -/
theorem s5n2_arccos_mem {c x₁ x₂ : ℝ} (h1 : 0 ≤ x₁) (h12 : x₁ ≤ x₂) (h2 : x₂ ≤ π)
    (hc1 : Real.cos x₂ < c) (hc2 : c < Real.cos x₁) : Real.arccos c ∈ Ioo x₁ x₂ := by
  constructor
  · calc x₁ = Real.arccos (Real.cos x₁) := (Real.arccos_cos h1 (by linarith)).symm
      _ < Real.arccos c :=
        Real.arccos_lt_arccos (by linarith [Real.neg_one_le_cos x₂]) hc2 (Real.cos_le_one _)
  · calc Real.arccos c < Real.arccos (Real.cos x₂) :=
          Real.arccos_lt_arccos (Real.neg_one_le_cos _) hc1 (by linarith [Real.cos_le_one x₁])
      _ = x₂ := Real.arccos_cos (by linarith) h2

/-! ### $\Lambda$ 在表第一行与 $\beta$ 附近的有理点 -/

/-- $\log x=\log(2^kx)-k\log2$。 -/
theorem s5n2_log_eq_sub {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.log x = Real.log (2 ^ k * x) - k * Real.log 2 := by
  rw [Real.log_mul (by positivity) hx.ne', Real.log_pow]
  ring

/-- $\Lambda(0.159)>0.3413$（真值约 $0.3413903$）。 -/
theorem s5n2_lobachevsky_0159_gt : (3413 / 10000 : ℝ) < lobachevsky (159 / 1000) := by
  have ha := s5a_pi_gt
  have hθ0 : (0 : ℝ) < 159 / 1000 := by norm_num
  have hlow := lobPartial_le_lobachevsky 9 hθ0 (by linarith)
  have hsplit : Real.log (2 * (159 / 1000)) = Real.log (159 / 125) - 2 * Real.log 2 := by
    rw [s5n2_log_eq_sub (by norm_num) 2]; norm_num
  rw [s5c_lobPartial_nine, hsplit] at hlow
  have h2 := s5a_log_le_series (y := (159 / 125 : ℝ)) 8 (by norm_num [abs_lt])
  rw [abs_of_neg (by norm_num)] at h2
  norm_num [Finset.sum_range_succ] at h2
  have hl2 := Real.log_two_gt_d9
  norm_num at hlow ⊢
  linarith

/-- $\Lambda(0.161)<0.3437$（真值约 $0.3436778$）。 -/
theorem s5n2_lobachevsky_0161_lt : lobachevsky (161 / 1000) < (3437 / 10000 : ℝ) := by
  have ha := s5a_pi_gt
  have hθ0 : (0 : ℝ) < 161 / 1000 := by norm_num
  have hup := lobachevsky_le_lobPartial_add 9 hθ0 (by linarith)
  have hR := s5c_rem_le 9 hθ0.le
  have hsplit : Real.log (2 * (161 / 1000)) = Real.log (161 / 125) - 2 * Real.log 2 := by
    rw [s5n2_log_eq_sub (by norm_num) 2]; norm_num
  rw [s5c_lobPartial_nine, hsplit] at hup
  have h1 := s5a_series_le_log (y := (161 / 125 : ℝ)) 8 (by norm_num [abs_lt])
  rw [abs_of_neg (by norm_num)] at h1
  norm_num [Finset.sum_range_succ] at h1
  have hl2' := Real.log_two_lt_d9
  norm_num at hR hup ⊢
  linarith

/-- $\Lambda(0.098)>0.2577$（真值约 $0.2577571$）。 -/
theorem s5n2_lobachevsky_0098_gt : (2577 / 10000 : ℝ) < lobachevsky (98 / 1000) := by
  have ha := s5a_pi_gt
  have hθ0 : (0 : ℝ) < 98 / 1000 := by norm_num
  have hlow := lobPartial_le_lobachevsky 9 hθ0 (by linarith)
  have hsplit : Real.log (2 * (98 / 1000)) = Real.log (98 / 125) - 2 * Real.log 2 := by
    rw [s5n2_log_eq_sub (by norm_num) 2]; norm_num
  rw [s5c_lobPartial_nine, hsplit] at hlow
  have h2 := s5a_log_le_series (y := (98 / 125 : ℝ)) 8 (by norm_num [abs_lt])
  rw [abs_of_pos (by norm_num)] at h2
  norm_num [Finset.sum_range_succ] at h2
  have hl2 := Real.log_two_gt_d9
  norm_num at hlow ⊢
  linarith

/-- $\Lambda(0.100)<0.2611$（真值约 $0.2609994$）。 -/
theorem s5n2_lobachevsky_0100_lt : lobachevsky (100 / 1000) < (2611 / 10000 : ℝ) := by
  have ha := s5a_pi_gt
  have hθ0 : (0 : ℝ) < 100 / 1000 := by norm_num
  have hup := lobachevsky_le_lobPartial_add 9 hθ0 (by linarith)
  have hR := s5c_rem_le 9 hθ0.le
  have hsplit : Real.log (2 * (100 / 1000)) = Real.log (4 / 5) - 2 * Real.log 2 := by
    rw [s5n2_log_eq_sub (by norm_num) 2]; norm_num
  rw [s5c_lobPartial_nine, hsplit] at hup
  have h1 := s5a_series_le_log (y := (4 / 5 : ℝ)) 8 (by norm_num [abs_lt])
  rw [abs_of_pos (by norm_num)] at h1
  norm_num [Finset.sum_range_succ] at h1
  have hl2' := Real.log_two_lt_d9
  norm_num at hR hup ⊢
  linarith

/-- $\Lambda(0.261)<0.4317$（真值约 $0.4316620$）。 -/
theorem s5n2_lobachevsky_0261_lt : lobachevsky (261 / 1000) < (4317 / 10000 : ℝ) := by
  have ha := s5a_pi_gt
  have hθ0 : (0 : ℝ) < 261 / 1000 := by norm_num
  have hup := lobachevsky_le_lobPartial_add 9 hθ0 (by linarith)
  have hR := s5c_rem_le 9 hθ0.le
  have hsplit : Real.log (2 * (261 / 1000)) = Real.log (261 / 250) - 1 * Real.log 2 := by
    rw [s5n2_log_eq_sub (by norm_num) 1]; norm_num
  rw [s5c_lobPartial_nine, hsplit] at hup
  have h1 := s5a_series_le_log (y := (261 / 250 : ℝ)) 8 (by norm_num [abs_lt])
  rw [abs_of_neg (by norm_num)] at h1
  norm_num [Finset.sum_range_succ] at h1
  have hl2' := Real.log_two_lt_d9
  norm_num at hR hup ⊢
  linarith

/-- $\Lambda(0.257)>0.4289$（真值约 $0.4289860$）。 -/
theorem s5n2_lobachevsky_0257_gt : (4289 / 10000 : ℝ) < lobachevsky (257 / 1000) := by
  have ha := s5a_pi_gt
  have hθ0 : (0 : ℝ) < 257 / 1000 := by norm_num
  have hlow := lobPartial_le_lobachevsky 9 hθ0 (by linarith)
  have hsplit : Real.log (2 * (257 / 1000)) = Real.log (257 / 250) - 1 * Real.log 2 := by
    rw [s5n2_log_eq_sub (by norm_num) 1]; norm_num
  rw [s5c_lobPartial_nine, hsplit] at hlow
  have h2 := s5a_log_le_series (y := (257 / 250 : ℝ)) 8 (by norm_num [abs_lt])
  rw [abs_of_neg (by norm_num)] at h2
  norm_num [Finset.sum_range_succ] at h2
  have hl2 := Real.log_two_gt_d9
  norm_num at hlow ⊢
  linarith

/-- $\Lambda(0.425)<0.4984$（真值约 $0.4983508$）。 -/
theorem s5n2_lobachevsky_0425_lt : lobachevsky (425 / 1000) < (4984 / 10000 : ℝ) := by
  have ha := s5a_pi_gt
  have hθ0 : (0 : ℝ) < 425 / 1000 := by norm_num
  have hup := lobachevsky_le_lobPartial_add 9 hθ0 (by linarith)
  have hR := s5c_rem_le 9 hθ0.le
  rw [s5c_lobPartial_nine] at hup
  have h1 := s5a_series_le_log (y := (2 * (425 / 1000) : ℝ)) 10 (by norm_num [abs_lt])
  rw [abs_of_pos (by norm_num)] at h1
  norm_num [Finset.sum_range_succ] at h1
  norm_num at hR hup ⊢
  linarith

/-! ### 表第一行 -/

/-- $s\in(0.159,0.161)$、$t\in(0.098,0.100)$ 时 $-2.8<G(s,t)<-2.6$。$s,t,s+t$ 都在 $\Lambda$ 的递增区间
$[0,\pi/6]$ 内，用端点的值夹住。 -/
theorem s5n2_GFn_row_one_bounds {s t : ℝ} (hs : s ∈ Ioo (159 / 1000 : ℝ) (161 / 1000))
    (ht : t ∈ Ioo (98 / 1000 : ℝ) (100 / 1000)) : -28 / 10 < GFn s t ∧ GFn s t < -26 / 10 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  have hmem : ∀ x : ℝ, 0 ≤ x → x ≤ 261 / 1000 → x ∈ Icc 0 (π / 6) :=
    fun x h0 h1 => ⟨h0, by linarith⟩
  have m := lobachevsky_monotoneOn
  have e1 := m (hmem (159 / 1000) (by norm_num) (by norm_num)) (hmem s (by linarith) (by linarith))
    hs1.le
  have e2 := m (hmem s (by linarith) (by linarith)) (hmem (161 / 1000) (by norm_num) (by norm_num))
    hs2.le
  have e3 := m (hmem (98 / 1000) (by norm_num) (by norm_num)) (hmem t (by linarith) (by linarith))
    ht1.le
  have e4 := m (hmem t (by linarith) (by linarith)) (hmem (100 / 1000) (by norm_num) (by norm_num))
    ht2.le
  have e5 := m (hmem (257 / 1000) (by norm_num) (by norm_num))
    (hmem (s + t) (by linarith) (by linarith)) (by linarith)
  have e6 := m (hmem (s + t) (by linarith) (by linarith))
    (hmem (261 / 1000) (by norm_num) (by norm_num)) (by linarith)
  have l1 := s5n2_lobachevsky_0159_gt
  have l2 := s5n2_lobachevsky_0161_lt
  have l3 := s5n2_lobachevsky_0098_gt
  have l4 := s5n2_lobachevsky_0100_lt
  have l5 := s5n2_lobachevsky_0257_gt
  have l6 := s5n2_lobachevsky_0261_lt
  have hu : uConst = 97 / 500 := rfl
  unfold GFn
  rw [hu]
  constructor <;> linarith

/-- 表第一行的 $s_0,t_0$：$Z\in(0.38637,0.38639)$ 时 $s_0(Z)\in(0.159,0.161)$、$t_0(Z)\in(0.098,0.100)$。 -/
theorem s5n2_s0_t0_row_one {Z : ℝ} (hZ : Z ∈ Ioo (38637 / 100000 : ℝ) (38639 / 100000)) :
    s0Of Z ∈ Ioo (159 / 1000 : ℝ) (161 / 1000) ∧ t0Of Z ∈ Ioo (98 / 1000 : ℝ) (100 / 1000) := by
  have ha := s5a_pi_gt
  obtain ⟨hZ1, hZ2⟩ := hZ
  have hZ0 : 0 < Z := by linarith
  have c1 := s5n2_cos_bounds (x := 159 / 1000) (by norm_num) (by norm_num)
  have c2 := s5n2_cos_bounds (x := 161 / 1000) (by norm_num) (by norm_num)
  have c3 := s5n2_cos_bounds (x := 98 / 1000) (by norm_num) (by norm_num)
  have c4 := s5n2_cos_bounds (x := 100 / 1000) (by norm_num) (by norm_num)
  norm_num at c1 c2 c3 c4
  have hprod := mul_pos (sub_pos.2 hZ1) (sub_pos.2 hZ2)
  constructor
  · apply s5n2_arccos_mem (by norm_num) (by norm_num) (by linarith)
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith [c2.2]
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith [c1.1]
  · -- $\sqrt Z\in(0.621586,0.621603)$
    have hB1 : (621586 / 1000000 : ℝ) < Real.sqrt Z := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have hB2 : Real.sqrt Z < 621603 / 1000000 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    unfold t0Of
    apply s5n2_arccos_mem (by norm_num) (by norm_num) (by linarith)
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith [c4.2]
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith [c3.1]

/-! ### 表第二行 -/

/-- 表第二行的 $s_0,t_0$：$Z\in(1.79172,1.79174)$ 时 $s_0(Z)\in(0.829,0.831)$、$t_0(Z)\in(1.727,1.729)$。
$t_0$ 接近 $\pi/2$，$\cos$ 在那里用 $\cos x=-\sin(x-\pi/2)$ 估计。 -/
theorem s5n2_s0_t0_row_two {Z : ℝ} (hZ : Z ∈ Ioo (179172 / 100000 : ℝ) (179174 / 100000)) :
    s0Of Z ∈ Ioo (829 / 1000 : ℝ) (831 / 1000) ∧ t0Of Z ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000) := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  obtain ⟨hZ1, hZ2⟩ := hZ
  have hZ0 : 0 < Z := by linarith
  have hprod := mul_pos (sub_pos.2 hZ1) (sub_pos.2 hZ2)
  constructor
  · have c1 := s5n2_cos_bounds (x := 829 / 1000) (by norm_num) (by norm_num)
    have c2 := s5n2_cos_bounds (x := 831 / 1000) (by norm_num) (by norm_num)
    norm_num at c1 c2
    apply s5n2_arccos_mem (by norm_num) (by norm_num) (by linarith)
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith [c2.2]
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith [c1.1]
  · -- $\sqrt Z\in(1.338551,1.338559)$
    have hB1 : (1338551 / 1000000 : ℝ) < Real.sqrt Z := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have hB2 : Real.sqrt Z < 1338559 / 1000000 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    -- $\cos(1.727)=-\sin w>-w$，$w=1.727-\pi/2>0$
    have hw0 : 0 < (1727 / 1000 : ℝ) - π / 2 := by linarith
    have k1 : -((1727 / 1000 : ℝ) - π / 2) < Real.cos (1727 / 1000) := by
      have := Real.sin_lt hw0
      rw [Real.sin_sub_pi_div_two] at this
      linarith
    -- $\cos(1.729)=-\sin w'<-(w'-w'^3/6)$，$w'=1.729-\pi/2$
    have hw0' : 0 < (1729 / 1000 : ℝ) - π / 2 := by linarith
    have k2 : Real.cos (1729 / 1000) <
        -(((1729 / 1000 : ℝ) - π / 2) - ((1729 / 1000 : ℝ) - π / 2) ^ 3 / 6) := by
      have := Real.sin_gt_sub_cube hw0'
      rw [Real.sin_sub_pi_div_two] at this
      linarith
    have hw3 : ((1729 / 1000 : ℝ) - π / 2) ^ 3 ≤ (1729 / 1000 - 314159265 / 200000000) ^ 3 :=
      pow_le_pow_left₀ hw0'.le (by linarith) 3
    norm_num at hw3
    unfold t0Of
    apply s5n2_arccos_mem (by norm_num) (by norm_num) (by linarith)
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith [k2, hw3]
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith [k1]

/-! ### $\beta=\arcsin(1/(2a))$ -/

/-- $\arcsin(1/(2a))\in(0.424,0.425)$（真值约 $0.4244602$）：由 $\sin0.424<1/(2a)<\sin0.425$ 与 $\arcsin$ 的单调性。 -/
theorem s5n2_arcsin_mem :
    Real.arcsin (1 / (2 * aConst)) ∈ Ioo (424 / 1000 : ℝ) (425 / 1000) := by
  have he := s5c_exp_u_bounds
  have ha : aConst = Real.exp (97 / 500) := rfl
  have hs1 := Real.sin_bound (x := 424 / 1000) (by norm_num [abs_of_pos])
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 424 / 1000)] at hs1
  have hs1' := (abs_le.mp hs1).2
  have hs2 := Real.sin_gt_sub_cube (x := 425 / 1000) (by norm_num)
  norm_num at hs1' hs2
  have hx1 : 1 / (2 * aConst) < 411830 / 1000000 := by
    rw [ha, div_lt_iff₀ (by positivity)]; linarith [he.1]
  have hx2 : (411828 / 1000000 : ℝ) < 1 / (2 * aConst) := by
    rw [ha, lt_div_iff₀ (by positivity)]; linarith [he.2]
  constructor
  · calc (424 / 1000 : ℝ) = Real.arcsin (Real.sin (424 / 1000)) :=
          (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [s5a_pi_gt])).symm
      _ < Real.arcsin (1 / (2 * aConst)) :=
          Real.arcsin_lt_arcsin (by linarith [Real.neg_one_le_sin (424 / 1000 : ℝ)])
            (by linarith) (by linarith)
  · calc Real.arcsin (1 / (2 * aConst)) < Real.arcsin (Real.sin (425 / 1000)) :=
          Real.arcsin_lt_arcsin (by linarith) (by linarith) (Real.sin_le_one _)
      _ = 425 / 1000 :=
          Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [s5a_pi_gt])

end LinearVolumeBound
