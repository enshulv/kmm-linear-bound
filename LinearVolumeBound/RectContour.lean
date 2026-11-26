module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# 矩形围道与留数（原稿第 257 行用到）

原稿第 257 行：「沿矩形 $I\times[-3,3]$ 的边界正向积分 $(\pi/h)p(z)/\sin(\pi z/h)$。被积函数在矩形内恰有极点
$hk$（$P\le k\le Q$），留数为 $(-1)^kp(hk)$，故积分除以 $2\pi i$ 恰好恢复交替和。」

Mathlib `v4.36.0` 只有矩形上的 Cauchy–Goursat 定理（`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`），
没有一般留数定理，也没有矩形上的 Cauchy 积分公式。本文件的路线：

1. 以极点为中心的矩形上 $\oint\frac{dz}{z-c}=2\pi i$：四条边直接积分，得 $4i(\arctan\frac ab+\arctan\frac ba)=2\pi i$。
2. 矩形上的 Cauchy 积分公式：$\varphi(z)/(z-c)=\operatorname{dslope}\varphi\,c\,(z)+\varphi(c)/(z-c)$，前一项套
   Cauchy–Goursat。这与第 2 节 `residue_identity` 的「扣掉主部、单极点用 Cauchy 积分公式」是同一种办法。
3. 把 $I\times[-T,T]$ 按半整数格线切成以 $hk$ 为中心的小矩形，每个小矩形恰含一个极点；相邻小矩形的公共竖边
   互相抵消。每个小矩形上 $(\pi/h)/\sin(\pi z/h)=\psi_k(z)/(z-hk)$，$\psi_k$ 用 `dslope` 补上可去奇点，
   $\psi_k(hk)=(-1)^k$。

全部陈述均已证出，无 `sorry`。
-/

@[expose] public section

namespace LinearVolumeBound

open Complex MeasureTheory intervalIntegral Set
open scoped Interval

/-- 矩形 $[\operatorname{Re}z,\operatorname{Re}w]\times[\operatorname{Im}z,\operatorname{Im}w]$ 边界上的正向围道积分，
写法与 Mathlib `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` 的左端相同。 -/
noncomputable def rectBoundary (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I * (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I * (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

/-- 水平线段上 $\int_{-a}^a\frac{ds}{s+i\beta}=-2i\arctan(a/\beta)$（$\beta\ne0$），由原函数
$\frac12\log(s^2+\beta^2)-i\arctan(s/\beta)$。 -/
theorem s5p_integral_inv_horizontal (a : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    (∫ s in -a..a, ((s : ℂ) + β * I)⁻¹) = -2 * I * (Real.arctan (a / β) : ℂ) := by
  have hpos : ∀ s : ℝ, 0 < s ^ 2 + β ^ 2 := fun s => by positivity
  have hz0 : ∀ s : ℝ, (s : ℂ) + β * I ≠ 0 := fun s h => by
    have := congrArg im h; simp at this; exact hβ this
  set F : ℝ → ℂ := fun s => ((1 / 2 * Real.log (s ^ 2 + β ^ 2) : ℝ) : ℂ) -
    I * (Real.arctan (s / β) : ℂ) with hF
  have hder : ∀ s : ℝ, HasDerivAt F (((s : ℂ) + β * I)⁻¹) s := by
    intro s
    have h1 := (((hasDerivAt_pow 2 s).add_const (β ^ 2)).log (hpos s).ne').const_mul (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => Real.arctan (s / β)) (1 / (1 + (s / β) ^ 2) * (1 / β)) s := by
      have := ((hasDerivAt_id s).div_const β).arctan
      simpa using this
    have h3 := (h1.ofReal_comp).sub (h2.ofReal_comp.const_mul I)
    convert h3 using 1
    have hz := hz0 s
    have hd : ((s ^ 2 + β ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hpos s).ne'
    have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
    apply inv_eq_of_mul_eq_one_right
    push_cast at hd ⊢
    norm_num
    field_simp
    ring_nf
    simp only [I_sq]
    linear_combination ((β : ℂ) ^ 2 - s * β * I) * mul_inv_cancel₀ hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
    ((Continuous.inv₀ (by fun_prop) hz0).intervalIntegrable _ _)]
  simp only [hF]
  rw [neg_sq, neg_div, Real.arctan_neg]
  push_cast
  ring

/-- 竖直线段上 $\int_{-b}^b\frac{dt}{\alpha+it}=2\arctan(b/\alpha)$（$\alpha\ne0$）。 -/
theorem s5p_integral_inv_vertical (b : ℝ) {α : ℝ} (hα : α ≠ 0) :
    (∫ t in -b..b, ((α : ℂ) + t * I)⁻¹) = 2 * (Real.arctan (b / α) : ℂ) := by
  have e : ∀ t : ℝ, ((α : ℂ) + t * I)⁻¹ = -I * ((t : ℂ) + ((-α : ℝ) : ℂ) * I)⁻¹ := by
    intro t
    rw [show (t : ℂ) + ((-α : ℝ) : ℂ) * I = -I * ((α : ℂ) + t * I) by
      push_cast; ring_nf; rw [I_sq]; ring, mul_inv, inv_neg, Complex.inv_I]
    ring_nf
    rw [I_sq]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, s5p_integral_inv_horizontal b (neg_ne_zero.2 hα), div_neg,
    Real.arctan_neg]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- 以 $c$ 为中心、半宽 $a$、半高 $b$ 的矩形上 $\oint\frac{dz}{z-c}=2\pi i$。 -/
theorem rectBoundary_inv_sub_centered (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rectBoundary (fun z => (z - c)⁻¹) (c - a - b * I) (c + a + b * I) = 2 * Real.pi * I := by
  have hre1 : (c - a - b * I).re = c.re - a := by simp
  have him1 : (c - a - b * I).im = c.im - b := by simp
  have hre2 : (c + a + b * I).re = c.re + a := by simp
  have him2 : (c + a + b * I).im = c.im + b := by simp
  unfold rectBoundary
  rw [hre1, him1, hre2, him2]
  have eh : ∀ (β : ℝ), (fun x : ℝ => ((x : ℂ) + ((c.im + β : ℝ) : ℂ) * I - c)⁻¹) =
      fun x : ℝ => (((x - c.re : ℝ) : ℂ) + (β : ℂ) * I)⁻¹ := by
    intro β; ext x; congr 1; apply Complex.ext <;> simp
  have ev : ∀ (α : ℝ), (fun y : ℝ => (((c.re + α : ℝ) : ℂ) + (y : ℂ) * I - c)⁻¹) =
      fun y : ℝ => ((α : ℂ) + ((y - c.im : ℝ) : ℂ) * I)⁻¹ := by
    intro α; ext y; congr 1; apply Complex.ext <;> simp
  have hb1 := eh (-b)
  have hb2 := eh b
  have hv1 := ev a
  have hv2 := ev (-a)
  simp only [← sub_eq_add_neg] at hb1 hv2
  rw [hb1, hb2, hv1, hv2,
    intervalIntegral.integral_comp_sub_right (fun s : ℝ => ((s : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹),
    intervalIntegral.integral_comp_sub_right (fun s : ℝ => ((s : ℂ) + (b : ℂ) * I)⁻¹),
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => ((a : ℂ) + (t : ℂ) * I)⁻¹),
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => (((-a : ℝ) : ℂ) + (t : ℂ) * I)⁻¹)]
  rw [show c.re - a - c.re = -a by ring, show c.re + a - c.re = a by ring,
    show c.im - b - c.im = -b by ring, show c.im + b - c.im = b by ring]
  rw [s5p_integral_inv_horizontal a (neg_ne_zero.2 hb.ne'), s5p_integral_inv_horizontal a hb.ne',
    s5p_integral_inv_vertical b ha.ne', s5p_integral_inv_vertical b (neg_ne_zero.2 ha.ne'),
    div_neg, div_neg, Real.arctan_neg, Real.arctan_neg]
  have hsum : Real.arctan (a / b) + Real.arctan (b / a) = Real.pi / 2 := by
    have := Real.arctan_inv_of_pos (div_pos ha hb)
    rw [inv_div] at this
    linarith
  have hsumc : (Real.arctan (a / b) : ℂ) + (Real.arctan (b / a) : ℂ) = (Real.pi / 2 : ℝ) := by
    exact_mod_cast hsum
  push_cast at hsumc ⊢
  linear_combination 4 * I * hsumc

/-- 一条边上把 $\varphi(p)/(p-c)$ 拆成 $\operatorname{dslope}\varphi\,c\,(p)+\varphi(c)/(p-c)$ 再分别积分。 -/
theorem s5p_edge_split {φ : ℂ → ℂ} {c : ℂ} (p : ℝ → ℂ) (hp : Continuous p) (s t : ℝ)
    (hne : ∀ x ∈ uIcc s t, p x ≠ c) (hD : ContinuousOn (dslope φ c) (p '' uIcc s t)) :
    (∫ x in s..t, φ (p x) / (p x - c)) =
      (∫ x in s..t, dslope φ c (p x)) + φ c * ∫ x in s..t, (p x - c)⁻¹ := by
  have h1 : ContinuousOn (fun x => dslope φ c (p x)) (uIcc s t) :=
    hD.comp hp.continuousOn (mapsTo_image _ _)
  have h2 : ContinuousOn (fun x => (p x - c)⁻¹) (uIcc s t) :=
    (hp.sub continuous_const).continuousOn.inv₀ fun x hx => sub_ne_zero.2 (hne x hx)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1.intervalIntegrable
    (h2.intervalIntegrable.const_mul _)]
  refine intervalIntegral.integral_congr fun x hx => ?_
  have hx' := sub_ne_zero.2 (hne x hx)
  show _ = dslope φ c (p x) + φ c * (p x - c)⁻¹
  rw [dslope_of_ne _ (hne x hx), slope_def_field]
  field_simp
  ring

/-- 矩形上的 Cauchy 积分公式：$\varphi$ 在闭矩形的每一点全纯、$c$ 是矩形中心时
$\oint\frac{\varphi(z)}{z-c}dz=2\pi i\,\varphi(c)$。 -/
theorem rectBoundary_cauchy_centered {φ : ℂ → ℂ} (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hφ : ∀ z ∈ ([[c.re - a, c.re + a]] ×ℂ [[c.im - b, c.im + b]]), DifferentiableAt ℂ φ z) :
    rectBoundary (fun z => φ z / (z - c)) (c - a - b * I) (c + a + b * I) = 2 * Real.pi * I * φ c := by
  set R := [[c.re - a, c.re + a]] ×ℂ [[c.im - b, c.im + b]] with hR
  have hab : 0 < min a b := lt_min ha hb
  have hball : Metric.ball c (min a b) ⊆ R := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 : |z.re - c.re| < a := by
      have := Complex.abs_re_le_norm (z - c); simp at this; linarith [min_le_left a b]
    have h2 : |z.im - c.im| < b := by
      have := Complex.abs_im_le_norm (z - c); simp at this; linarith [min_le_right a b]
    rw [hR, mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    rw [abs_lt] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hDs : DifferentiableOn ℂ (dslope φ c) R := by
    intro z hz
    by_cases hzc : z = c
    · subst hzc
      have hdo : DifferentiableOn ℂ φ (Metric.ball z (min a b)) := fun w hw =>
        (hφ w (hball hw)).differentiableWithinAt
      exact (((differentiableOn_dslope (Metric.ball_mem_nhds _ hab)).2 hdo).differentiableAt
        (Metric.ball_mem_nhds _ hab)).differentiableWithinAt
    · exact ((differentiableAt_dslope_of_ne hzc).2 (hφ z hz)).differentiableWithinAt
  have hre1 : (c - a - b * I).re = c.re - a := by simp
  have him1 : (c - a - b * I).im = c.im - b := by simp
  have hre2 : (c + a + b * I).re = c.re + a := by simp
  have him2 : (c + a + b * I).im = c.im + b := by simp
  have hCG := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope φ c)
    (c - a - b * I) (c + a + b * I) (by rw [hre1, him1, hre2, him2]; exact hDs)
  have hinv := rectBoundary_inv_sub_centered c ha hb
  unfold rectBoundary at hinv ⊢
  rw [hre1, him1, hre2, him2] at hCG hinv ⊢
  have hDc := hDs.continuousOn
  have hmemH : ∀ y ∈ ({c.im - b, c.im + b} : Set ℝ), ∀ x ∈ uIcc (c.re - a) (c.re + a),
      ((x : ℂ) + y * I) ∈ R := by
    intro y hy x hx
    rw [hR, mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    refine ⟨hx, ?_⟩
    rcases hy with rfl | rfl
    · exact left_mem_uIcc
    · exact right_mem_uIcc
  have hmemV : ∀ x ∈ ({c.re - a, c.re + a} : Set ℝ), ∀ y ∈ uIcc (c.im - b) (c.im + b),
      ((x : ℂ) + y * I) ∈ R := by
    intro x hx y hy
    rw [hR, mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    refine ⟨?_, hy⟩
    rcases hx with rfl | rfl
    · exact left_mem_uIcc
    · exact right_mem_uIcc
  have hneH : ∀ y ∈ ({c.im - b, c.im + b} : Set ℝ), ∀ x : ℝ, ((x : ℂ) + y * I) ≠ c := by
    intro y hy x h
    have := congrArg im h
    simp at this
    rcases hy with rfl | rfl <;> linarith
  have hneV : ∀ x ∈ ({c.re - a, c.re + a} : Set ℝ), ∀ y : ℝ, ((x : ℂ) + y * I) ≠ c := by
    intro x hx y h
    have := congrArg re h
    simp at this
    rcases hx with rfl | rfl <;> linarith
  have eH : ∀ y ∈ ({c.im - b, c.im + b} : Set ℝ),
      (∫ x : ℝ in c.re - a..c.re + a, φ (x + y * I) / ((x : ℂ) + y * I - c)) =
        (∫ x : ℝ in c.re - a..c.re + a, dslope φ c (x + y * I)) +
          φ c * ∫ x : ℝ in c.re - a..c.re + a, ((x : ℂ) + y * I - c)⁻¹ := fun y hy =>
    s5p_edge_split (fun x : ℝ => (x : ℂ) + y * I) (by fun_prop) _ _ (fun x _ => hneH y hy x)
      (hDc.mono (by rintro _ ⟨x, hx, rfl⟩; exact hmemH y hy x hx))
  have eV : ∀ x ∈ ({c.re - a, c.re + a} : Set ℝ),
      (∫ y : ℝ in c.im - b..c.im + b, φ (x + y * I) / ((x : ℂ) + y * I - c)) =
        (∫ y : ℝ in c.im - b..c.im + b, dslope φ c (x + y * I)) +
          φ c * ∫ y : ℝ in c.im - b..c.im + b, ((x : ℂ) + y * I - c)⁻¹ := fun x hx =>
    s5p_edge_split (fun y : ℝ => (x : ℂ) + y * I) (by fun_prop) _ _ (fun y _ => hneV x hx y)
      (hDc.mono (by rintro _ ⟨y, hy, rfl⟩; exact hmemV x hx y hy))
  rw [eH _ (by simp), eH _ (by simp), eV _ (by simp), eV _ (by simp)]
  simp only [smul_eq_mul] at hCG
  linear_combination hCG + φ c * hinv

/-- 横向拼接，只要求两条水平边上可积：公共竖边的两个积分在代数上互相抵消，不需要可积。 -/
theorem s3a_rectBoundary_add_adjacent_of_integrable {f : ℂ → ℂ} {x₀ x₁ x₂ y₀ y₁ : ℝ}
    (hb₁ : IntervalIntegrable (fun x : ℝ => f (x + y₀ * I)) volume x₀ x₁)
    (hb₂ : IntervalIntegrable (fun x : ℝ => f (x + y₀ * I)) volume x₁ x₂)
    (ht₁ : IntervalIntegrable (fun x : ℝ => f (x + y₁ * I)) volume x₀ x₁)
    (ht₂ : IntervalIntegrable (fun x : ℝ => f (x + y₁ * I)) volume x₁ x₂) :
    rectBoundary f (x₀ + y₀ * I) (x₁ + y₁ * I) + rectBoundary f (x₁ + y₀ * I) (x₂ + y₁ * I) =
      rectBoundary f (x₀ + y₀ * I) (x₂ + y₁ * I) := by
  unfold rectBoundary
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  rw [← intervalIntegral.integral_add_adjacent_intervals hb₁ hb₂,
    ← intervalIntegral.integral_add_adjacent_intervals ht₁ ht₂]
  ring

/-- 横向拼接：$[x_0,x_1]$ 与 $[x_1,x_2]$ 两个矩形的边界积分之和等于 $[x_0,x_2]$ 的边界积分（公共竖边抵消），
四个角之间的各边连续即可。按原稿位置陈述，本节主链不经过。
主链用的是只要求水平边可积的 `s3a_rectBoundary_add_adjacent_of_integrable`。 -/
theorem rectBoundary_add_adjacent {f : ℂ → ℂ} {x₀ x₁ x₂ y₀ y₁ : ℝ}
    (hf : ContinuousOn f ([[x₀, x₂]] ×ℂ [[y₀, y₁]])) (h01 : x₀ ≤ x₁) (h12 : x₁ ≤ x₂) :
    rectBoundary f (x₀ + y₀ * I) (x₁ + y₁ * I) + rectBoundary f (x₁ + y₀ * I) (x₂ + y₁ * I) =
      rectBoundary f (x₀ + y₀ * I) (x₂ + y₁ * I) := by
  have hint : ∀ y ∈ ({y₀, y₁} : Set ℝ), ∀ a b : ℝ, a ∈ [[x₀, x₂]] → b ∈ [[x₀, x₂]] →
      IntervalIntegrable (fun x : ℝ => f (x + y * I)) volume a b := by
    intro y hy a b ha hb
    apply ContinuousOn.intervalIntegrable
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_
    intro x hx
    rw [mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    refine ⟨uIcc_subset_uIcc ha hb hx, ?_⟩
    rcases hy with rfl | rfl
    · exact left_mem_uIcc
    · exact right_mem_uIcc
  have m0 : x₀ ∈ [[x₀, x₂]] := left_mem_uIcc
  have m2 : x₂ ∈ [[x₀, x₂]] := right_mem_uIcc
  have m1 : x₁ ∈ [[x₀, x₂]] := by rw [uIcc_of_le (h01.trans h12)]; exact ⟨h01, h12⟩
  exact s3a_rectBoundary_add_adjacent_of_integrable (hint y₀ (by simp) _ _ m0 m1)
    (hint y₀ (by simp) _ _ m1 m2) (hint y₁ (by simp) _ _ m0 m1) (hint y₁ (by simp) _ _ m1 m2)

/-- 两个函数在闭矩形的边界上相等时，边界积分相等。 -/
theorem s3a_rectBoundary_congr {f g : ℂ → ℂ} {z w : ℂ}
    (hfg : ∀ u ∈ ([[z.re, w.re]] ×ℂ [[z.im, w.im]]),
      (u.re = z.re ∨ u.re = w.re ∨ u.im = z.im ∨ u.im = w.im) → f u = g u) :
    rectBoundary f z w = rectBoundary g z w := by
  have hH : ∀ y ∈ ({z.im, w.im} : Set ℝ),
      (∫ x : ℝ in z.re..w.re, f (x + y * I)) = ∫ x : ℝ in z.re..w.re, g (x + y * I) := by
    intro y hy
    refine intervalIntegral.integral_congr fun x hx => ?_
    refine hfg _ ?_ ?_
    · rw [mem_reProdIm]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      refine ⟨hx, ?_⟩
      rcases hy with rfl | rfl
      · exact left_mem_uIcc
      · exact right_mem_uIcc
    · simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one, ofReal_re, zero_add,
        add_zero]
      rcases hy with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have hV : ∀ x ∈ ({z.re, w.re} : Set ℝ),
      (∫ y : ℝ in z.im..w.im, f (x + y * I)) = ∫ y : ℝ in z.im..w.im, g (x + y * I) := by
    intro x hx
    refine intervalIntegral.integral_congr fun y hy => ?_
    refine hfg _ ?_ ?_
    · rw [mem_reProdIm]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      refine ⟨?_, hy⟩
      rcases hx with rfl | rfl
      · exact left_mem_uIcc
      · exact right_mem_uIcc
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  unfold rectBoundary
  rw [hH z.im (by simp), hH w.im (by simp), hV z.re (by simp), hV w.re (by simp)]

/-- 以 $hk$ 为中心、宽 $h$、高 $2T$ 的小格内，$\sin(\pi z/h)$ 只在 $z=hk$ 处为零。 -/
theorem s3a_sin_ne_zero_cell {h T : ℝ} (hh : 0 < h) (k : ℕ) {z : ℂ}
    (hz : z ∈ ([[h * (k - 1 / 2), h * (k + 1 / 2)]] ×ℂ [[-T, T]])) (hne : z ≠ (h * k : ℂ)) :
    Complex.sin (Real.pi * z / h) ≠ 0 := by
  intro hs
  obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp hs
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hzm : z = (h * m : ℂ) := by
    have e : z = (Real.pi * z / h) * h / Real.pi := by field_simp
    rw [e, hm]
    field_simp
  rw [mem_reProdIm, uIcc_of_le (by nlinarith), hzm] at hz
  have hre : ((h : ℂ) * (m : ℂ)).re = h * m := by simp
  rw [hre] at hz
  obtain ⟨⟨h1, h2⟩, -⟩ := hz
  have hm1 : (m : ℝ) ≤ k + 1 / 2 := le_of_mul_le_mul_left h2 hh
  have hm2 : (k : ℝ) - 1 / 2 ≤ m := le_of_mul_le_mul_left h1 hh
  have e1 : m ≤ (k : ℤ) := by
    by_contra hc
    have : (k : ℤ) + 1 ≤ m := by omega
    have : (k : ℝ) + 1 ≤ m := by exact_mod_cast this
    linarith
  have e2 : (k : ℤ) ≤ m := by
    by_contra hc
    have : m + 1 ≤ (k : ℤ) := by omega
    have : (m : ℝ) + 1 ≤ k := by exact_mod_cast this
    linarith
  have hmk : m = (k : ℤ) := le_antisymm e1 e2
  apply hne
  rw [hzm, hmk]
  push_cast
  ring

/-- 单个小格上的留数：以 $hk$ 为中心、宽 $h$、高 $2T$ 的矩形上，
$\oint(\pi/h)p(z)/\sin(\pi z/h)\,dz=2\pi i(-1)^kp(hk)$。 -/
theorem s3a_rect_cell {p : ℂ → ℂ} {h T : ℝ} (hh : 0 < h) (hT : 0 < T) (k : ℕ)
    (hp : ∀ z ∈ ([[h * (k - 1 / 2), h * (k + 1 / 2)]] ×ℂ [[-T, T]]), DifferentiableAt ℂ p z) :
    rectBoundary (fun z => (Real.pi / h) * p z / Complex.sin (Real.pi * z / h))
        (((h * (k - 1 / 2) : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I)
        (((h * (k + 1 / 2) : ℝ) : ℂ) + ((T : ℝ) : ℂ) * I) =
      2 * Real.pi * I * ((-1 : ℂ) ^ k * p (h * k)) := by
  set c : ℂ := (h * k : ℂ) with hc
  set s : ℂ → ℂ := fun w => Complex.sin (Real.pi * w / h) with hs
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hck : Real.pi * c / h = k * Real.pi := by rw [hc]; field_simp
  have hsc : s c = 0 := by simp only [hs]; rw [hck]; exact Complex.sin_nat_mul_pi k
  have hds : HasDerivAt s (Complex.cos (Real.pi * c / h) * (Real.pi / h)) c := by
    have := (((hasDerivAt_id c).const_mul (Real.pi : ℂ)).div_const (h : ℂ)).csin
    simpa [hs, mul_div_assoc] using this
  have hderiv : deriv s c = (Real.pi / h) * (-1 : ℂ) ^ k := by
    have hcos : Complex.cos (k * Real.pi) = (-1 : ℂ) ^ k := by
      have := Real.cos_nat_mul_pi k
      exact_mod_cast this
    rw [hds.deriv, hck, hcos]
    ring
  have hsd : Differentiable ℂ s := by simp only [hs]; fun_prop
  have hdsl : Differentiable ℂ (dslope s c) := fun z =>
    ((differentiableOn_dslope Filter.univ_mem).2 hsd.differentiableOn).differentiableAt
      Filter.univ_mem
  set R := [[h * (k - 1 / 2), h * (k + 1 / 2)]] ×ℂ [[-T, T]] with hR
  have hdsl_ne : ∀ z ∈ R, dslope s c z ≠ 0 := by
    intro z hz
    by_cases hzc : z = c
    · rw [hzc, dslope_same, hderiv]
      exact mul_ne_zero (div_ne_zero hpi0 hh0) (pow_ne_zero _ (by norm_num))
    · rw [dslope_of_ne _ hzc, slope_def_field, hsc, sub_zero]
      exact div_ne_zero (s3a_sin_ne_zero_cell hh k hz hzc) (sub_ne_zero.2 hzc)
  set φ : ℂ → ℂ := fun z => (Real.pi / h) * p z * (dslope s c z)⁻¹ with hφ
  have hφc : φ c = (-1 : ℂ) ^ k * p c := by
    simp only [hφ]
    rw [dslope_same, hderiv, mul_inv, ← inv_pow, inv_neg, inv_one]
    field_simp
  have hcre : c.re = h * k := by simp [hc]
  have hcim : c.im = 0 := by simp [hc]
  have hR' : [[c.re - h / 2, c.re + h / 2]] ×ℂ [[c.im - T, c.im + T]] = R := by
    rw [hcre, hcim, zero_sub, zero_add, hR]
    congr 2 <;> ring
  have hφd : ∀ z ∈ ([[c.re - h / 2, c.re + h / 2]] ×ℂ [[c.im - T, c.im + T]]),
      DifferentiableAt ℂ φ z := by
    rw [hR']
    intro z hz
    exact ((hp z hz).const_mul _).mul ((hdsl z).inv (hdsl_ne z hz))
  have hcell := rectBoundary_cauchy_centered c (by linarith : 0 < h / 2) hT hφd
  rw [hφc] at hcell
  have e1 : ((h * (k - 1 / 2) : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I = c - ((h / 2 : ℝ) : ℂ) - (T : ℂ) * I := by
    rw [hc]; push_cast; ring
  have e2 : ((h * (k + 1 / 2) : ℝ) : ℂ) + ((T : ℝ) : ℂ) * I = c + ((h / 2 : ℝ) : ℂ) + (T : ℂ) * I := by
    rw [hc]; push_cast; ring
  rw [e1, e2, ← hcell]
  apply s3a_rectBoundary_congr
  intro u hu hedge
  have hre1 : (c - ((h / 2 : ℝ) : ℂ) - (T : ℂ) * I).re = c.re - h / 2 := by simp
  have him1 : (c - ((h / 2 : ℝ) : ℂ) - (T : ℂ) * I).im = c.im - T := by simp
  have hre2 : (c + ((h / 2 : ℝ) : ℂ) + (T : ℂ) * I).re = c.re + h / 2 := by simp
  have him2 : (c + ((h / 2 : ℝ) : ℂ) + (T : ℂ) * I).im = c.im + T := by simp
  rw [hre1, him1, hre2, him2] at hu hedge
  rw [hR'] at hu
  have huc : u ≠ c := by
    intro huc
    rw [huc] at hedge
    rcases hedge with h1 | h1 | h1 | h1 <;> linarith
  have hsu : s u ≠ 0 := s3a_sin_ne_zero_cell hh k hu huc
  have hsub : u - c ≠ 0 := sub_ne_zero.2 huc
  simp only [hφ]
  rw [dslope_of_ne _ huc, slope_def_field, hsc, sub_zero]
  simp only [hs] at hsu ⊢
  field_simp

/-- 「沿矩形 $I\times[-T,T]$ 的边界正向积分 $(\pi/h)p(z)/\sin(\pi z/h)$……积分除以 $2\pi i$ 恰好恢复交替和」：
$p$ 在闭矩形的邻域上全纯时，围道积分等于 $2\pi i\sum_{k=P}^Q(-1)^kp(hk)$。 -/
theorem rectBoundary_alternating_sum {p : ℂ → ℂ} {h T : ℝ} (hh : 0 < h) (hT : 0 < T) {P Q : ℕ}
    (hPQ : P ≤ Q)
    (hp : ∀ z ∈ ([[h * (P - 1 / 2), h * (Q + 1 / 2)]] ×ℂ [[-T, T]]), DifferentiableAt ℂ p z) :
    rectBoundary (fun z => (Real.pi / h) * p z / Complex.sin (Real.pi * z / h))
        (h * (P - 1 / 2) - T * I) (h * (Q + 1 / 2) + T * I) =
      2 * Real.pi * I * ∑ k ∈ Finset.Icc P Q, (-1 : ℂ) ^ k * p (h * k) := by
  set f : ℂ → ℂ := fun z => (Real.pi / h) * p z / Complex.sin (Real.pi * z / h) with hf
  set xL : ℝ := h * (P - 1 / 2) with hxL
  set xR : ℝ := h * (Q + 1 / 2) with hxR
  have hLR : xL ≤ xR := by
    have : (P : ℝ) ≤ Q := by exact_mod_cast hPQ
    rw [hxL, hxR]; nlinarith
  -- 两条水平边上被积函数连续，故在 $[x_L,x_R]$ 的任何子区间上可积
  have hint : ∀ y ∈ ({-T, T} : Set ℝ), ∀ a b : ℝ, a ∈ Icc xL xR → b ∈ Icc xL xR →
      IntervalIntegrable (fun x : ℝ => f (x + y * I)) volume a b := by
    intro y hy a b ha hb
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have hxI : x ∈ Icc xL xR := (uIcc_subset_Icc ha hb) hx
    have hmem : ((x : ℂ) + y * I) ∈ ([[h * (P - 1 / 2), h * (Q + 1 / 2)]] ×ℂ [[-T, T]]) := by
      rw [mem_reProdIm, uIcc_of_le hLR, uIcc_of_le (by linarith)]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      refine ⟨hxI, ?_⟩
      rcases hy with rfl | rfl
      · exact ⟨le_rfl, by linarith⟩
      · exact ⟨by linarith, le_rfl⟩
    have hsin : Complex.sin (Real.pi * ((x : ℂ) + y * I) / h) ≠ 0 := by
      intro hs
      obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp hs
      have him := congrArg Complex.im hm
      have hy0 : y ≠ 0 := by rcases hy with rfl | rfl <;> [exact neg_ne_zero.2 hT.ne'; exact hT.ne']
      simp only [mul_im, ofReal_re, ofReal_im, add_im, I_re, I_im, mul_zero, mul_one, zero_add,
        add_re, mul_re, sub_self, add_zero, intCast_re, intCast_im, div_ofReal_im, zero_mul] at him
      have : Real.pi * y / h = 0 := by rw [← him]
      rcases div_eq_zero_iff.mp this with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact Real.pi_ne_zero h2
        · exact hy0 h2
      · exact hh.ne' h1
    have hpc : ContinuousAt (fun x : ℝ => p ((x : ℂ) + y * I)) x :=
      ContinuousAt.comp (g := p) (hp _ hmem).continuousAt (by fun_prop)
    have hsc : ContinuousAt (fun x : ℝ => Complex.sin (Real.pi * ((x : ℂ) + y * I) / h)) x := by
      fun_prop
    exact ((continuousAt_const.mul hpc).div hsc hsin).continuousWithinAt
  have hmemL : ∀ k : ℕ, P ≤ k → k ≤ Q + 1 → h * ((k : ℝ) - 1 / 2) ∈ Icc xL xR := by
    intro k hk1 hk2
    have e1 : (P : ℝ) ≤ k := by exact_mod_cast hk1
    have e2 : (k : ℝ) ≤ Q + 1 := by exact_mod_cast hk2
    rw [hxL, hxR]
    constructor <;> nlinarith
  -- 每个小格都在大矩形内，套 `s3a_rect_cell`
  have hcell : ∀ k : ℕ, P ≤ k → k ≤ Q →
      rectBoundary f (((h * (k - 1 / 2) : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I)
          (((h * (k + 1 / 2) : ℝ) : ℂ) + ((T : ℝ) : ℂ) * I) =
        2 * Real.pi * I * ((-1 : ℂ) ^ k * p (h * k)) := by
    intro k hk1 hk2
    apply s3a_rect_cell hh hT k
    intro z hz
    apply hp
    rw [mem_reProdIm] at hz ⊢
    refine ⟨?_, hz.2⟩
    have e1 : (P : ℝ) ≤ k := by exact_mod_cast hk1
    have e2 : (k : ℝ) ≤ Q := by exact_mod_cast hk2
    have hsub : [[h * ((k : ℝ) - 1 / 2), h * ((k : ℝ) + 1 / 2)]] ⊆
        [[h * ((P : ℝ) - 1 / 2), h * ((Q : ℝ) + 1 / 2)]] := by
      apply uIcc_subset_uIcc <;> rw [uIcc_of_le (by nlinarith)] <;> constructor <;> nlinarith
    exact hsub hz.1
  -- 逐格拼接
  have hsum : ∀ n : ℕ, P + n ≤ Q →
      rectBoundary f (((h * (P - 1 / 2) : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I)
          (((h * ((P + n : ℕ) + 1 / 2) : ℝ) : ℂ) + ((T : ℝ) : ℂ) * I) =
        2 * Real.pi * I * ∑ k ∈ Finset.Icc P (P + n), (-1 : ℂ) ^ k * p (h * k) := by
    intro n
    induction n with
    | zero =>
      intro hn
      rw [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
      exact hcell P le_rfl hPQ
    | succ n ih =>
      intro hn
      have hk := hcell (P + n + 1) (by omega) hn
      have e1 : ((P + n + 1 : ℕ) : ℝ) - 1 / 2 = ((P + n : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
      rw [e1] at hk
      have m0 := hmemL P le_rfl (by omega)
      have m1 := hmemL (P + n + 1) (by omega) (by omega)
      have m2 := hmemL (P + n + 2) (by omega) (by omega)
      rw [e1] at m1
      have e2 : ((P + n + 2 : ℕ) : ℝ) - 1 / 2 = ((P + (n + 1) : ℕ) : ℝ) + 1 / 2 := by
        push_cast; ring
      rw [e2] at m2
      have hadd := s3a_rectBoundary_add_adjacent_of_integrable (f := f)
        (hint (-T) (by simp) _ _ m0 m1) (hint (-T) (by simp) _ _ m1 m2)
        (hint T (by simp) _ _ m0 m1) (hint T (by simp) _ _ m1 m2)
      rw [← hadd, ih (by omega), show P + (n + 1) = P + n + 1 by ring, hk,
        Finset.sum_Icc_succ_top (by omega)]
      ring
  have hfin := hsum (Q - P) (by omega)
  rw [show P + (Q - P) = Q by omega] at hfin
  have c1 : (h : ℂ) * (P - 1 / 2) - T * I = ((h * (P - 1 / 2) : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I := by
    push_cast; ring
  have c2 : (h : ℂ) * (Q + 1 / 2) + T * I = ((h * (Q + 1 / 2) : ℝ) : ℂ) + ((T : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [c1, c2]
  exact hfin

end LinearVolumeBound
