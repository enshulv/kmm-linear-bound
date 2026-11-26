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

本文件只有陈述，证明留 `sorry`（可行性探查）。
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

/-- 横向拼接：$[x_0,x_1]$ 与 $[x_1,x_2]$ 两个矩形的边界积分之和等于 $[x_0,x_2]$ 的边界积分（公共竖边抵消），
四个角之间的各边连续即可。 -/
theorem rectBoundary_add_adjacent {f : ℂ → ℂ} {x₀ x₁ x₂ y₀ y₁ : ℝ}
    (hf : ContinuousOn f ([[x₀, x₂]] ×ℂ [[y₀, y₁]])) (h01 : x₀ ≤ x₁) (h12 : x₁ ≤ x₂) :
    rectBoundary f (x₀ + y₀ * I) (x₁ + y₁ * I) + rectBoundary f (x₁ + y₀ * I) (x₂ + y₁ * I) =
      rectBoundary f (x₀ + y₀ * I) (x₂ + y₁ * I) := by
  sorry

/-- 「沿矩形 $I\times[-T,T]$ 的边界正向积分 $(\pi/h)p(z)/\sin(\pi z/h)$……积分除以 $2\pi i$ 恰好恢复交替和」：
$p$ 在闭矩形的邻域上全纯时，围道积分等于 $2\pi i\sum_{k=P}^Q(-1)^kp(hk)$。 -/
theorem rectBoundary_alternating_sum {p : ℂ → ℂ} {h T : ℝ} (hh : 0 < h) (hT : 0 < T) {P Q : ℕ}
    (hPQ : P ≤ Q)
    (hp : ∀ z ∈ ([[h * (P - 1 / 2), h * (Q + 1 / 2)]] ×ℂ [[-T, T]]), DifferentiableAt ℂ p z) :
    rectBoundary (fun z => (Real.pi / h) * p z / Complex.sin (Real.pi * z / h))
        (h * (P - 1 / 2) - T * I) (h * (Q + 1 / 2) + T * I) =
      2 * Real.pi * I * ∑ k ∈ Finset.Icc P Q, (-1 : ℂ) ^ k * p (h * k) := by
  sorry

end LinearVolumeBound
