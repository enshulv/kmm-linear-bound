module

public import LinearVolumeBound.Section6PiEnd
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-!
# 第 6 节（二）：$0$-端角与引理 6.1（原稿第 460 至 506 行）

接 `Section6PiEnd.lean`。第四行角为 $0$、余下七角之和为 $3\pi$。次序照原稿：

1. 第 462 行：引理 6.1 的陈述。
2. 第 466 行：$\rho=0$，四个循环匹配与 $E_0<93/25$。
3. 第 468 至 480 行：低径向段 $[0,3/4]$，$\mathrm{Li}_2$ 插值、切线、两端点与三个有理界。
4. 第 482 至 498 行：高径向段 $[3/4,1]$，十二项平均 $G_\rho$、$A_x$、径向导数恒等式与 $G_\rho-G$ 的积分式。
5. 第 500 至 504 行：$A_x$ 的上界与四个区域的估计。
6. 第 506 行：$D>0$、$D=0$ 两种情形与紧性。

记号：第 460 行的 $U=\Lambda(\pi/6)$ 直接写 `lobachevsky (π / 6)`（与第 7 节的 $U=4\sin^2s$ 不同）；$\ell_2=\log2$ 写
`Real.log 2`；第 482 行的倾斜系数 $\lambda=-u+D/2$ 叫 `highTilt`，$D=-\log\rho$ 直接写 `-Real.log ρ`。

## Lean 的约定值

- `Real.log 0 = 0`：`highTilt` 与 `gRho` 里的 $\log\rho$ 只在 $\rho\in[3/4,1]$ 上使用，$\rho>0$。
- `Real.cot` 在 $\sin=0$ 处取 $0$：`aX x θ` 在 $\theta\in\{0,\pi\}$ 时按约定为 $0$。径向导数恒等式与 $G_\rho-G$ 的积分式只在
  $\theta\in(0,\pi)$ 上陈述（在端点上 Lean 的值使等式不成立）；四个区域的估计在闭区间上陈述，原稿第 500 行写「端点由连续性覆盖」。
- `tsum` 对不可和级数取 $0$：`dilog` 只在 $[0,3/4]$ 上使用，级数由几何级数控制；`lobRhoRadial` 只在 $0<w<1$ 上使用。
- 区间积分对不可积函数取 $0$：$x\mapsto A_x(\theta)$ 在 $[0,D]$ 上连续，可积。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set

/-! ### 定义（第 468、482、491、494 行） -/

/-- 二重对数 $\operatorname{Li}_2(x)=\sum_{n\ge1}x^n/n^2$（第 468 行）。求和下标从 $0$ 起，第 $n$ 项对应原稿的 $n+1$。 -/
noncomputable def dilog (x : ℝ) : ℝ := ∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ 2

/-- 倾斜系数 $\lambda=-u+D/2$，$D=-\log\rho$（第 482 行）。 -/
noncomputable def highTilt (ρ : ℝ) : ℝ := -uConst + -Real.log ρ / 2

/-- $G_\rho(s,t)=3\Lambda_\rho(s)+4\Lambda_\rho(t)-6\Lambda(s+t)-2\Lambda(t)-\lambda(3s+4t-3\pi)$（第 491 行），即
$F_\rho(s,t)-\lambda(3s+4t-3\pi)$。 -/
noncomputable def gRho (ρ s t : ℝ) : ℝ := fRho ρ s t - highTilt ρ * (3 * s + 4 * t - 3 * π)

/-- $A_x(\theta)=\arctan(\tanh(x/2)\cot\theta)$，$0<\theta<\pi$（第 494 行）。 -/
noncomputable def aX (x θ : ℝ) : ℝ := Real.arctan (Real.tanh (x / 2) * Real.cot θ)

/-! ### 定义的锚点 -/

/-- 本模块内部：$\operatorname{Li}_2$ 的级数在 $[0,1)$ 上可和（几何级数控制）。 -/
private theorem s6b1_dilog_summable {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable (fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg (pow_nonneg h0 _) (by positivity))
    (fun n => ?_) ((summable_geometric_of_lt_one h0 h1).mul_left x)
  have hd : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 ≤ x ^ (n + 1) := div_le_self (pow_nonneg h0 _) hd
    _ = x * x ^ n := by ring

/-- 本模块内部：$\operatorname{Li}_2$ 自第 $k$ 项起的尾项不超过几何级数上界 $x^{k+1}/(k+1)^2\cdot(1-x)^{-1}$。 -/
private theorem s6b1_dilog_tail {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (k : ℕ) :
    ∑' i : ℕ, x ^ (i + k + 1) / (((i + k : ℕ) : ℝ) + 1) ^ 2 ≤
      x ^ (k + 1) / ((k : ℝ) + 1) ^ 2 * (1 - x)⁻¹ := by
  have hgs : Summable (fun i : ℕ => x ^ (k + 1) / ((k : ℝ) + 1) ^ 2 * x ^ i) :=
    (summable_geometric_of_lt_one h0 h1).mul_left _
  have hnn : ∀ i : ℕ, 0 ≤ x ^ (i + k + 1) / (((i + k : ℕ) : ℝ) + 1) ^ 2 := fun i =>
    div_nonneg (pow_nonneg h0 _) (by positivity)
  have hterm : ∀ i : ℕ, x ^ (i + k + 1) / (((i + k : ℕ) : ℝ) + 1) ^ 2 ≤
      x ^ (k + 1) / ((k : ℝ) + 1) ^ 2 * x ^ i := by
    intro i
    have hk : (k : ℝ) ≤ ((i + k : ℕ) : ℝ) := by
      push_cast
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have hA : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    have hd : ((k : ℝ) + 1) ^ 2 ≤ (((i + k : ℕ) : ℝ) + 1) ^ 2 := by
      have hk1 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hp : 0 ≤ x ^ (k + 1) * x ^ i := mul_nonneg (pow_nonneg h0 _) (pow_nonneg h0 _)
    have e : x ^ (i + k + 1) = x ^ (k + 1) * x ^ i := by ring
    have e2 : x ^ (k + 1) / ((k : ℝ) + 1) ^ 2 * x ^ i = x ^ (k + 1) * x ^ i / ((k : ℝ) + 1) ^ 2 := by
      ring
    rw [e, e2]
    exact div_le_div_of_nonneg_left hp hA hd
  calc ∑' i : ℕ, x ^ (i + k + 1) / (((i + k : ℕ) : ℝ) + 1) ^ 2
      ≤ ∑' i : ℕ, x ^ (k + 1) / ((k : ℝ) + 1) ^ 2 * x ^ i :=
        Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le hnn hterm hgs) hgs
    _ = x ^ (k + 1) / ((k : ℝ) + 1) ^ 2 * (1 - x)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1]

/-- 锚点：$\operatorname{Li}_2(1/4)\approx0.267653$。 -/
theorem dilog_quarter : 2676 / 10000 < dilog (1 / 4) ∧ dilog (1 / 4) < 2677 / 10000 := by
  have hs := s6b1_dilog_summable (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hsplit : ∑ n ∈ Finset.range 5, (1 / 4 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 +
      ∑' i : ℕ, (1 / 4 : ℝ) ^ (i + 5 + 1) / (((i + 5 : ℕ) : ℝ) + 1) ^ 2 = dilog (1 / 4) :=
    hs.sum_add_tsum_nat_add 5
  have htail := s6b1_dilog_tail (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num) 5
  have hnn : 0 ≤ ∑' i : ℕ, (1 / 4 : ℝ) ^ (i + 5 + 1) / (((i + 5 : ℕ) : ℝ) + 1) ^ 2 :=
    tsum_nonneg fun i => by positivity
  have hfin : (2676 / 10000 : ℝ) < ∑ n ∈ Finset.range 5, (1 / 4 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 ∧
      ∑ n ∈ Finset.range 5, (1 / 4 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 < 26765 / 100000 := by
    norm_num [Finset.sum_range_succ]
  have htb : (1 / 4 : ℝ) ^ (5 + 1) / (((5 : ℕ) : ℝ) + 1) ^ 2 * (1 - 1 / 4)⁻¹ < 1 / 100000 := by
    norm_num
  constructor
  · linarith [hfin.1]
  · linarith [hfin.2]

/-- 本模块内部：$0.2876<\log(4/3)<0.2877$（$\log(1+1/3)=2\sum_k 7^{-2k-1}/(2k+1)$，取前两项、前三项加几何余项）。 -/
private theorem s6b2_log_four_thirds_bounds :
    2876 / 10000 < Real.log (4 / 3) ∧ Real.log (4 / 3) < 2877 / 10000 := by
  have h := Real.hasSum_log_one_add_inv (a := (3 : ℝ)) (by norm_num)
  rw [show (1 : ℝ) + 3⁻¹ = 4 / 3 by norm_num] at h
  have hnn : ∀ k : ℕ, 0 ≤ 2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * 3 + 1)) ^ (2 * k + 1) :=
    fun k => by positivity
  have hL := sum_le_hasSum (Finset.range 2) (fun k _ => hnn k) h
  have ht := (hasSum_nat_add_iff' 3).mpr h
  have hgeo := (hasSum_geometric_of_lt_one (r := (1 / 49 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (2 * (1 / 7 : ℝ) ^ 7)
  have hle : ∀ n : ℕ, 2 * (1 / (2 * ((n + 3 : ℕ) : ℝ) + 1)) * (1 / (2 * 3 + 1)) ^ (2 * (n + 3) + 1) ≤
      2 * (1 / 7 : ℝ) ^ 7 * (1 / 49 : ℝ) ^ n := by
    intro n
    have hp : (1 / (2 * 3 + 1) : ℝ) ^ (2 * (n + 3) + 1) = (1 / 7 : ℝ) ^ 7 * (1 / 49 : ℝ) ^ n := by
      rw [show (1 / 49 : ℝ) = (1 / 7) ^ 2 by norm_num, ← pow_mul, ← pow_add]
      norm_num
      ring_nf
    have hden : 1 / (2 * ((n + 3 : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [hp]
    have hpos : (0 : ℝ) ≤ (1 / 7 : ℝ) ^ 7 * (1 / 49 : ℝ) ^ n := by positivity
    nlinarith
  have hT := hasSum_le hle ht hgeo
  constructor
  · have : (2876 / 10000 : ℝ) < ∑ k ∈ Finset.range 2,
        2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * 3 + 1)) ^ (2 * k + 1) := by
      norm_num [Finset.sum_range_succ]
    linarith
  · have : ∑ k ∈ Finset.range 3, 2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * 3 + 1)) ^ (2 * k + 1) +
        2 * (1 / 7 : ℝ) ^ 7 * (1 - 1 / 49)⁻¹ < 2877 / 10000 := by
      norm_num [Finset.sum_range_succ]
    linarith

/-- 锚点：$\rho=1$ 时 $\lambda=-u$；$\rho=3/4$ 时 $\lambda=-u+\log(4/3)/2\approx-0.050159$。 -/
theorem highTilt_anchor :
    highTilt 1 = -uConst ∧ -51 / 1000 < highTilt (3 / 4) ∧ highTilt (3 / 4) < -50 / 1000 := by
  have hlog : -Real.log (3 / 4 : ℝ) = Real.log (4 / 3) := by
    rw [← Real.log_inv]; norm_num
  have hb := s6b2_log_four_thirds_bounds
  unfold highTilt uConst
  rw [Real.log_one, hlog]
  refine ⟨by ring, ?_, ?_⟩ <;> linarith [hb.1, hb.2]

/-- 锚点：「特别地 $G_1=G$」（第 494 行）。 -/
theorem gRho_one (s t : ℝ) : gRho 1 s t = GFn s t := by
  unfold gRho fRho GFn
  rw [highTilt_anchor.1, lobachevskyRho_one, lobachevskyRho_one]
  ring

/-- 本模块内部：$\tanh(x/2)=(e^x-1)/(e^x+1)$。 -/
private theorem s6b2_tanh_half_eq (x : ℝ) : Real.tanh (x / 2) = (Real.exp x - 1) / (Real.exp x + 1) := by
  have he : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hpos := Real.exp_pos (x / 2)
  rw [Real.tanh_eq, he, Real.exp_neg]
  field_simp

/-- 本模块内部：$x=-\log w$ 时 $\tanh(x/2)=(1-w)/(1+w)$。 -/
private theorem s6b2_tanh_half_neg_log {w : ℝ} (hw : 0 < w) :
    Real.tanh (-Real.log w / 2) = (1 - w) / (1 + w) := by
  rw [s6b2_tanh_half_eq, Real.exp_neg, Real.exp_log hw]
  field_simp

/-- 本模块内部：$x\ge0$ 时 $\tanh(x/2)\ge0$。 -/
private theorem s6b2_tanh_half_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh (x / 2) := by
  rw [s6b2_tanh_half_eq]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  positivity

/-- 本模块内部：$x\ge0$ 时 $\tanh(x/2)\le x/2$（等价于 $(2-x)e^x\le2+x$）。 -/
private theorem s6b2_tanh_half_le {x : ℝ} (hx : 0 ≤ x) : Real.tanh (x / 2) ≤ x / 2 := by
  have key : (2 - x) * Real.exp x ≤ 2 + x := by
    have := s5b_le_of_hasDerivAt_nonneg (f := fun y => (2 + y) - (2 - y) * Real.exp y)
      (f' := fun y => 1 - (1 - y) * Real.exp y) hx (by fun_prop)
      (fun y _ => by
        have h := ((hasDerivAt_id' y).const_add 2).sub
          (((hasDerivAt_id' y).const_sub 2).mul (Real.hasDerivAt_exp y))
        exact h.congr_deriv (by ring))
      (fun y _ => by
        have h1 := Real.add_one_le_exp (-y)
        have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos y])
    simp at this
    linarith
  rw [s6b2_tanh_half_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- 本模块内部：$x\mapsto A_x(\theta)$ 连续。 -/
private theorem s6b2_continuous_aX_fst (θ : ℝ) : Continuous (fun x => aX x θ) := by
  have e : (fun x => aX x θ) = fun x => Real.arctan ((Real.exp x - 1) / (Real.exp x + 1) * Real.cot θ) := by
    funext x; unfold aX; rw [s6b2_tanh_half_eq]
  rw [e]
  have : ∀ x, Real.exp x + 1 ≠ 0 := fun x => by positivity
  fun_prop (disch := exact this _)

/-- 本模块内部：实部为正的复数辐角为 $\arctan(\mathrm{Im}/\mathrm{Re})$。 -/
private theorem s6b2_arg_eq_arctan {z : ℂ} (h : 0 < z.re) : Complex.arg z = Real.arctan (z.im / z.re) := by
  have habs := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h)
  rw [← Complex.tan_arg, Real.arctan_tan (by linarith [neg_abs_le (Complex.arg z)])
    (by linarith [le_abs_self (Complex.arg z)])]

/-- 本模块内部：$\sum_{n\ge1}w^n\sin(2n\theta)/n=\arctan\frac{w\sin2\theta}{1-w\cos2\theta}$（$0<w<1$），取 $-\log(1-we^{2i\theta})$ 级数的虚部。 -/
private theorem s6b2_hasSum_radial {w θ : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    HasSum (fun n : ℕ => w ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * θ) / ((n : ℝ) + 1))
      (Real.arctan (w * Real.sin (2 * θ) / (1 - w * Real.cos (2 * θ)))) := by
  set z : ℂ := (w : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) with hz
  have hnorm : ‖z‖ < 1 := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hw0, mul_one]
    exact hw1
  have h := Complex.imCLM.hasSum (Complex.hasSum_taylorSeries_neg_log' hnorm)
  have hterm : ∀ n : ℕ, Complex.imCLM (z ^ (n + 1) / ((n : ℂ) + 1)) =
      w ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) := by
    intro n
    have hp : z ^ (n + 1) = ((w ^ (n + 1) : ℝ) : ℂ) *
        Complex.exp (((2 * ((n : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [hz, mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    have hd : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [Complex.imCLM_apply, hp, hd, Complex.div_ofReal_im, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im]
  have hval : Complex.imCLM (-Complex.log (1 - z)) =
      Real.arctan (w * Real.sin (2 * θ) / (1 - w * Real.cos (2 * θ))) := by
    have hre : (1 - z).re = 1 - w * Real.cos (2 * θ) := by
      rw [hz, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have him : (1 - z).im = -(w * Real.sin (2 * θ)) := by
      rw [hz, Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, zero_sub]
    have hpos : 0 < 1 - w * Real.cos (2 * θ) := by
      nlinarith [Real.cos_le_one (2 * θ), Real.neg_one_le_cos (2 * θ)]
    rw [Complex.imCLM_apply, Complex.neg_im, Complex.log_im, s6b2_arg_eq_arctan (hre ▸ hpos), hre, him,
      neg_div, Real.arctan_neg, neg_neg]
  rw [← hval]
  exact h.congr_fun (fun n => (hterm n).symm) |>.congr_fun (fun n => rfl)

/-- 本模块内部：$0<\theta<\pi$ 时 $\arctan(\cot\theta)=\pi/2-\theta$。 -/
private theorem s6b2_arctan_cot {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : Real.arctan (Real.cot θ) = π / 2 - θ := by
  have ht : Real.tan (π / 2 - θ) = Real.cot θ := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.cot_eq_cos_div_sin]
  rw [← ht, Real.arctan_tan (by linarith [hθ.2]) (by linarith [hθ.1])]

/-- 本模块内部：$\arctan\frac{w\sin2\theta}{1-w\cos2\theta}=\pi/2-\theta-\arctan(\frac{1-w}{1+w}\cot\theta)$（反正切差角公式）。 -/
private theorem s6b2_radial_arctan_eq {w θ : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hθ : θ ∈ Ioo 0 π) :
    Real.arctan (w * Real.sin (2 * θ) / (1 - w * Real.cos (2 * θ))) =
      π / 2 - θ - Real.arctan ((1 - w) / (1 + w) * Real.cot θ) := by
  set c := Real.cot θ with hc
  set k := (1 - w) / (1 + w) with hk
  have hS : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hk0 : 0 ≤ k := div_nonneg (by linarith) (by linarith)
  have hmul : c * -(k * c) < 1 := by nlinarith [mul_self_nonneg c]
  rw [← s6b2_arctan_cot hθ, ← hc, show Real.arctan c - Real.arctan (k * c) =
    Real.arctan c + Real.arctan (-(k * c)) by rw [Real.arctan_neg]; ring, Real.arctan_add hmul]
  congr 1
  have hden : 0 < 1 - w * Real.cos (2 * θ) := by
    nlinarith [Real.cos_le_one (2 * θ), Real.neg_one_le_cos (2 * θ)]
  have hsc := Real.sin_sq_add_cos_sq θ
  rw [hc, hk, Real.cot_eq_cos_div_sin, Real.sin_two_mul, Real.cos_two_mul]
  rw [Real.cos_two_mul] at hden
  have h1w : (0 : ℝ) < 1 + w := by linarith
  field_simp
  have hD : Real.sin θ ^ 2 * (1 + w) - -(Real.cos θ ^ 2 * (1 - w)) ≠ 0 := by
    have : 0 < Real.sin θ ^ 2 * (1 + w) := by positivity
    nlinarith [sq_nonneg (Real.cos θ)]
  rw [eq_div_iff hD]
  linear_combination (2 * w * Real.cos θ * (1 + w)) * hsc

/-- 本模块内部：第 494 行的径向导数恒等式（`two_mul_lobRhoRadial_eq` 的证明）。 -/
private theorem s6b2_two_mul_lobRhoRadial {w θ : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hθ : θ ∈ Ioo 0 π) :
    2 * w * lobRhoRadial w θ = π / 2 - θ - aX (-Real.log w) θ := by
  have hs := s6b2_hasSum_radial (θ := θ) hw0 hw1
  have e : 2 * w * lobRhoRadial w θ =
      ∑' n : ℕ, w ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) := by
    unfold lobRhoRadial
    rw [← mul_assoc, show 2 * w * (1 / 2 : ℝ) = w by ring, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    ring
  rw [e, hs.tsum_eq, s6b2_radial_arctan_eq hw0 hw1 hθ, aX, s6b2_tanh_half_neg_log hw0]

/-- 本模块内部：$0<\rho\le1$、$0<\theta<\pi$ 时 $\Lambda_\rho(\theta)-\Lambda(\theta)=-\frac12\int_0^{-\log\rho}(\pi/2-\theta-A_x(\theta))\,dx$：
在 $w\in[\rho,1]$ 上对径向导数恒等式用微积分基本定理，再换元 $x=-\log w$；$w=1$ 端由 $\Lambda_1=\Lambda$ 接上。 -/
private theorem s6b2_lobRho_sub_lob {ρ θ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hθ : θ ∈ Ioo 0 π) :
    lobachevskyRho ρ θ - lobachevsky θ =
      -(1 / 2) * ∫ x in (0 : ℝ)..(-Real.log ρ), (π / 2 - θ - aX x θ) := by
  -- 第一步：$\Lambda_1(\theta)-\Lambda_\rho(\theta)=\int_\rho^1\partial_w\Lambda_w(\theta)\,dw$
  have hwcont : ContinuousOn (fun w => lobachevskyRho w θ) (Icc ρ 1) :=
    (continuousOn_lobachevskyRho_radial θ).mono fun w hw => ⟨by linarith [hw.1], hw.2⟩
  have hwderiv : ∀ w ∈ Ioo ρ 1, HasDerivAt (fun w => lobachevskyRho w θ)
      ((π / 2 - θ - aX (-Real.log w) θ) / (2 * w)) w := by
    intro w hw
    have hw0 : 0 < w := by linarith [hw.1]
    have hwne : w ≠ 0 := hw0.ne'
    refine (hasDerivAt_lobachevskyRho_radial (t := θ) hw0 hw.2).congr_deriv ?_
    have hr := s6b2_two_mul_lobRhoRadial hw0 hw.2 hθ
    rw [← hr]
    field_simp
  have hcontF : ContinuousOn (fun w : ℝ => (π / 2 - θ - aX (-Real.log w) θ) / (2 * w)) (Icc ρ 1) := by
    have hlog : ContinuousOn (fun w : ℝ => -Real.log w) (Icc ρ 1) :=
      (Real.continuousOn_log.mono fun w (hw : w ∈ Icc ρ 1) => (lt_of_lt_of_le hρ0 hw.1).ne').neg
    have haX : ContinuousOn (fun w : ℝ => aX (-Real.log w) θ) (Icc ρ 1) :=
      (s6b2_continuous_aX_fst θ).comp_continuousOn hlog
    exact (continuousOn_const.sub haX).div (continuousOn_const.mul continuousOn_id)
      fun w hw => (mul_pos two_pos (lt_of_lt_of_le hρ0 hw.1)).ne'
  have hint : IntervalIntegrable (fun w : ℝ => (π / 2 - θ - aX (-Real.log w) θ) / (2 * w))
      MeasureTheory.volume ρ 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hρ1]
    exact hcontF
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ1 hwcont hwderiv hint
  rw [lobachevskyRho_one] at hftc
  -- 第二步：$w\mapsto-\log w$ 换元，$dw/w=-dx$；$w=\rho$ 对应 $x=-\log\rho$，$w=1$ 对应 $x=0$
  have hsub : ∫ w in ρ..1, (π / 2 - θ - aX (-Real.log w) θ) / (2 * w) =
      ∫ x in (-Real.log ρ)..(-Real.log 1), -(1 / 2) * (π / 2 - θ - aX x θ) := by
    have hC := intervalIntegral.integral_comp_mul_deriv (a := ρ) (b := 1)
      (f := fun w => -Real.log w) (f' := fun w => -(w⁻¹))
      (g := fun x => -(1 / 2) * (π / 2 - θ - aX x θ))
      (fun w (hw : w ∈ Set.uIcc ρ 1) => by
        rw [Set.uIcc_of_le hρ1] at hw
        exact (Real.hasDerivAt_log (lt_of_lt_of_le hρ0 hw.1).ne').neg)
      (by
        rw [Set.uIcc_of_le hρ1]
        exact (continuousOn_id.inv₀ fun w (hw : w ∈ Icc ρ 1) => (lt_of_lt_of_le hρ0 hw.1).ne').neg)
      (continuous_const.mul (continuous_const.sub (s6b2_continuous_aX_fst θ)))
    refine (intervalIntegral.integral_congr (fun w hw => ?_)).trans hC
    simp only [Function.comp]
    ring
  rw [Real.log_one, neg_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_symm 0 (-Real.log ρ)] at hsub
  linarith

/-- 本模块内部：$x\mapsto A_x(\theta)$ 在任意区间上可积。 -/
private theorem s6b2_intervalIntegrable_aX (θ a b : ℝ) :
    IntervalIntegrable (fun x => aX x θ) MeasureTheory.volume a b :=
  (s6b2_continuous_aX_fst θ).intervalIntegrable _ _

/-- 本模块内部：第 497 行的积分式（`gRho_sub_GFn` 的证明，前提放宽到 $0<\rho\le1$）。 -/
private theorem s6b2_gRho_sub_GFn {ρ s t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hs : s ∈ Ioo 0 π) (ht : t ∈ Ioo 0 π) :
    gRho ρ s t - GFn s t =
      -(π * -Real.log ρ) / 4 + 1 / 2 * ∫ x in (0 : ℝ)..(-Real.log ρ), (3 * aX x s + 4 * aX x t) := by
  have hs' := s6b2_lobRho_sub_lob hρ0 hρ1 hs
  have ht' := s6b2_lobRho_sub_lob hρ0 hρ1 ht
  have e : ∀ θ : ℝ, ∫ x in (0 : ℝ)..(-Real.log ρ), (π / 2 - θ - aX x θ) =
      (-Real.log ρ) * (π / 2 - θ) - ∫ x in (0 : ℝ)..(-Real.log ρ), aX x θ := by
    intro θ
    rw [intervalIntegral.integral_sub intervalIntegrable_const (s6b2_intervalIntegrable_aX θ _ _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have e3 : ∫ x in (0 : ℝ)..(-Real.log ρ), (3 * aX x s + 4 * aX x t) =
      3 * (∫ x in (0 : ℝ)..(-Real.log ρ), aX x s) + 4 * ∫ x in (0 : ℝ)..(-Real.log ρ), aX x t := by
    rw [intervalIntegral.integral_add ((s6b2_intervalIntegrable_aX s _ _).const_mul 3)
      ((s6b2_intervalIntegrable_aX t _ _).const_mul 4), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [e] at hs' ht'
  rw [e3]
  unfold gRho fRho GFn highTilt
  linear_combination 3 * hs' + 4 * ht'

/-- 本模块内部：$0\le y\le0.14$ 时 $\arctan y\ge0.98y$（由 $\tan z\le z/(1-z^2/2)$）。 -/
private theorem s6b2_arctan_ge {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 14 / 100) : 98 / 100 * y ≤ Real.arctan y := by
  set z := 98 / 100 * y with hz
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z < π / 2 := by linarith [Real.pi_gt_three]
  have hcos : 1 - z ^ 2 / 2 ≤ Real.cos z := Real.one_sub_sq_div_two_le_cos
  have hcpos : 0 < 1 - z ^ 2 / 2 := by nlinarith
  have htan : Real.tan z ≤ y := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
    have hs := Real.sin_le hz0
    nlinarith
  calc z = Real.arctan (Real.tan z) := (Real.arctan_tan (by linarith) hz1).symm
    _ ≤ Real.arctan y := Real.arctan_le_arctan_iff.2 htan

/-- 本模块内部：$-0.14\le y\le0$ 时 $\arctan y\le0.98y$。 -/
private theorem s6b2_arctan_le_of_neg {y : ℝ} (h0 : -(14 / 100) ≤ y) (h1 : y ≤ 0) :
    Real.arctan y ≤ 98 / 100 * y := by
  have := s6b2_arctan_ge (y := -y) (by linarith) (by linarith)
  rw [Real.arctan_neg] at this
  linarith

/-- 本模块内部：$0\le x\le\log(4/3)$ 时 $\tanh(x/2)\ge3x/7$。 -/
private theorem s6b2_tanh_half_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ Real.log (4 / 3)) :
    3 / 7 * x ≤ Real.tanh (x / 2) := by
  rw [s6b2_tanh_half_eq, le_div_iff₀ (by positivity)]
  have he : Real.exp x ≤ 4 / 3 := by
    calc Real.exp x ≤ Real.exp (Real.log (4 / 3)) := Real.exp_le_exp.2 h1
      _ = 4 / 3 := Real.exp_log (by norm_num)
  have ha := Real.add_one_le_exp x
  nlinarith

/-- 本模块内部：$0.91<\cot0.83<0.92$（写成 $\pi/4+b$，真值约 $0.91457$）。 -/
private theorem s6b2_cot_083 : 91 / 100 < Real.cot (83 / 100) ∧ Real.cot (83 / 100) < 92 / 100 := by
  set b := 83 / 100 - π / 4 with hb
  have hb0 : 446 / 10000 < b := by linarith [Real.pi_lt_d4]
  have hb1 : b < 44625 / 1000000 := by linarith [Real.pi_gt_d4]
  have he : (83 / 100 : ℝ) = π / 4 + b := by rw [hb]; ring
  have hs1 := Real.sin_le (by linarith : (0 : ℝ) ≤ b)
  have hs0 := Real.sin_gt_sub_cube (by linarith : (0 : ℝ) < b)
  have hc0 : 1 - b ^ 2 / 2 ≤ Real.cos b := Real.one_sub_sq_div_two_le_cos
  have hc1 := Real.cos_le_one b
  have hsq : 0 < Real.sqrt 2 / 2 := by positivity
  have hcos : Real.cos (83 / 100) = Real.sqrt 2 / 2 * (Real.cos b - Real.sin b) := by
    rw [he, Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hsin : Real.sin (83 / 100) = Real.sqrt 2 / 2 * (Real.cos b + Real.sin b) := by
    rw [he, Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hpos : 0 < Real.cos b + Real.sin b := by nlinarith
  rw [Real.cot_eq_cos_div_sin, hcos, hsin, mul_div_mul_left _ _ hsq.ne']
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- 本模块内部：$-0.16<\cot1.728<-0.155$（写成 $\pi/2+a$，真值约 $-0.15857$）。 -/
private theorem s6b2_cot_1728 : -(16 / 100) < Real.cot (1728 / 1000) ∧ Real.cot (1728 / 1000) < -(155 / 1000) := by
  set a := 1728 / 1000 - π / 2 with ha
  have ha0 : 1572 / 10000 < a := by linarith [Real.pi_lt_d4]
  have ha1 : a < 15725 / 100000 := by linarith [Real.pi_gt_d4]
  have he : (1728 / 1000 : ℝ) = a + π / 2 := by rw [ha]; ring
  have hs1 := Real.sin_le (by linarith : (0 : ℝ) ≤ a)
  have hs0 := Real.sin_gt_sub_cube (by linarith : (0 : ℝ) < a)
  have hc0 : 1 - a ^ 2 / 2 ≤ Real.cos a := Real.one_sub_sq_div_two_le_cos
  have hc1 := Real.cos_le_one a
  have hcpos : 0 < Real.cos a := by nlinarith
  rw [Real.cot_eq_cos_div_sin, he, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_div]
  constructor
  · rw [neg_lt_neg_iff, div_lt_iff₀ hcpos]; nlinarith
  · rw [neg_lt_neg_iff, lt_div_iff₀ hcpos]; nlinarith

/-- 锚点：$G_{3/4}(0.83,1.728)\approx3.926295$（$G(0.83,1.728)\approx4.130571$）。 -/
theorem gRho_three_quarters_anchor :
    392 / 100 < gRho (3 / 4) (83 / 100) (1728 / 1000) ∧ gRho (3 / 4) (83 / 100) (1728 / 1000) < 393 / 100 := by
  have hpi3 := Real.pi_gt_three
  have hpl := Real.pi_lt_d4
  have hpg := Real.pi_gt_d4
  have hs : (83 / 100 : ℝ) ∈ Ioo 0 π := ⟨by norm_num, by linarith⟩
  have ht : (1728 / 1000 : ℝ) ∈ Ioo 0 π := ⟨by norm_num, by linarith⟩
  have hform := s6b2_gRho_sub_GFn (ρ := 3 / 4) (by norm_num) (by norm_num) hs ht
  have hlog : -Real.log (3 / 4 : ℝ) = Real.log (4 / 3) := by
    rw [← Real.log_inv]; norm_num
  rw [hlog] at hform
  obtain ⟨hD0, hD1⟩ := s6b2_log_four_thirds_bounds
  set D := Real.log (4 / 3) with hDdef
  obtain ⟨hcs0, hcs1⟩ := s6b2_cot_083
  obtain ⟨hct0, hct1⟩ := s6b2_cot_1728
  have hG0 := GFn_rational_point_gt_413
  have hG1 := GFn_rational_point_bounds.2
  rw [show (830 / 1000 : ℝ) = 83 / 100 by norm_num] at hG0 hG1
  set cs := Real.cot (83 / 100) with hcs
  set ct := Real.cot (1728 / 1000) with hct
  have hDpos : (0 : ℝ) ≤ D := by linarith
  have hxD : ∀ x ∈ Icc (0 : ℝ) D, 3 / 7 * x ≤ Real.tanh (x / 2) ∧ Real.tanh (x / 2) ≤ x / 2 ∧
      x / 2 ≤ 14385 / 100000 := fun x hx =>
    ⟨s6b2_tanh_half_ge hx.1 hx.2, s6b2_tanh_half_le hx.1, by linarith [hx.2]⟩
  -- 被积函数的逐点上下界（$\cot s>0$、$\cot t<0$）
  have hAs : ∀ x ∈ Icc (0 : ℝ) D, 21 / 50 * cs * x ≤ aX x (83 / 100) ∧ aX x (83 / 100) ≤ cs / 2 * x := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hxD x hx
    have hy0 : 0 ≤ Real.tanh (x / 2) * cs := by nlinarith
    have hy1 : Real.tanh (x / 2) * cs ≤ 14 / 100 := by nlinarith
    unfold aX
    constructor
    · have := s6b2_arctan_ge hy0 hy1; nlinarith
    · have := Real.arctan_le_self hy0; nlinarith
  have hAt : ∀ x ∈ Icc (0 : ℝ) D, ct / 2 * x ≤ aX x (1728 / 1000) ∧
      aX x (1728 / 1000) ≤ 21 / 50 * ct * x := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hxD x hx
    have hy0 : Real.tanh (x / 2) * ct ≤ 0 := by nlinarith
    have hy1 : -(14 / 100) ≤ Real.tanh (x / 2) * ct := by nlinarith
    unfold aX
    rw [← hct]
    constructor
    · have := Real.self_le_arctan hy0; nlinarith
    · have := s6b2_arctan_le_of_neg hy1 hy0; nlinarith
  have hlin : ∀ k : ℝ, ∫ x in (0 : ℝ)..D, k * x = k * (D ^ 2 / 2) := fun k => by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hcl : ∀ k : ℝ, IntervalIntegrable (fun x : ℝ => k * x) MeasureTheory.volume 0 D :=
    fun k => (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hIs0 := intervalIntegral.integral_mono_on hDpos (hcl _) (s6b2_intervalIntegrable_aX _ _ _)
    (fun x hx => (hAs x hx).1)
  have hIs1 := intervalIntegral.integral_mono_on hDpos (s6b2_intervalIntegrable_aX _ _ _) (hcl _)
    (fun x hx => (hAs x hx).2)
  have hIt0 := intervalIntegral.integral_mono_on hDpos (hcl _) (s6b2_intervalIntegrable_aX _ _ _)
    (fun x hx => (hAt x hx).1)
  have hIt1 := intervalIntegral.integral_mono_on hDpos (s6b2_intervalIntegrable_aX _ _ _) (hcl _)
    (fun x hx => (hAt x hx).2)
  rw [hlin] at hIs0 hIs1 hIt0 hIt1
  have e3 : ∫ x in (0 : ℝ)..D, (3 * aX x (83 / 100) + 4 * aX x (1728 / 1000)) =
      3 * (∫ x in (0 : ℝ)..D, aX x (83 / 100)) + 4 * ∫ x in (0 : ℝ)..D, aX x (1728 / 1000) := by
    rw [intervalIntegral.integral_add ((s6b2_intervalIntegrable_aX _ _ _).const_mul 3)
      ((s6b2_intervalIntegrable_aX _ _ _).const_mul 4), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [e3] at hform
  have hD2a : (2876 / 10000 : ℝ) ^ 2 ≤ D ^ 2 := by nlinarith
  have hD2b : D ^ 2 ≤ (2877 / 10000 : ℝ) ^ 2 := by nlinarith
  have hpD0 : π * D ≤ 31416 / 10000 * (2877 / 10000) := by nlinarith
  have hpD1 : 31415 / 10000 * (2876 / 10000) ≤ π * D := by nlinarith
  have hcs0' : 91 / 100 * (2876 / 10000 : ℝ) ^ 2 ≤ cs * D ^ 2 :=
    mul_le_mul hcs0.le hD2a (by positivity) (by linarith)
  have hcs1' : cs * D ^ 2 ≤ 92 / 100 * (2877 / 10000 : ℝ) ^ 2 :=
    mul_le_mul hcs1.le hD2b (by positivity) (by norm_num)
  have hct0' : -(16 / 100) * (2877 / 10000 : ℝ) ^ 2 ≤ ct * D ^ 2 := by
    have := mul_le_mul (le_of_lt (neg_lt_neg hct0)) hD2b (by positivity) (by norm_num)
    linarith
  have hct1' : ct * D ^ 2 ≤ -(155 / 1000) * (2876 / 10000 : ℝ) ^ 2 := by
    have := mul_le_mul (le_of_lt (neg_lt_neg hct1)) hD2a (by positivity) (by linarith)
    linarith
  constructor
  · linarith
  · linarith

/-- 本模块内部：$0\le x<1$ 时反正切级数前 $N$ 项的余项不超过 $x^{2N+1}/(1-x^2)$。 -/
private theorem s6b2_arctan_series_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (N : ℕ) :
    |Real.arctan x - ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ)| ≤
      x ^ (2 * N + 1) * (1 - x ^ 2)⁻¹ := by
  have h := Real.hasSum_arctan (x := x) (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
  set f : ℕ → ℝ := fun n => (-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) with hf
  have hsplit := h.summable.sum_add_tsum_nat_add N
  rw [h.tsum_eq] at hsplit
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hx20 : 0 ≤ x ^ 2 := sq_nonneg x
  have hb : ∀ i : ℕ, ‖f (i + N)‖ ≤ x ^ (2 * N + 1) * (x ^ 2) ^ i := by
    intro i
    simp only [hf, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg h0, Nat.abs_cast]
    rw [div_le_iff₀ (by positivity)]
    have hp : x ^ (2 * (i + N) + 1) = x ^ (2 * N + 1) * (x ^ 2) ^ i := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [hp]
    have hq : (0 : ℝ) ≤ x ^ (2 * N + 1) * (x ^ 2) ^ i := by positivity
    have h1' : (1 : ℝ) ≤ ((2 * (i + N) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    nlinarith
  have hgs : Summable (fun i : ℕ => x ^ (2 * N + 1) * (x ^ 2) ^ i) :=
    (summable_geometric_of_lt_one hx20 hx2).mul_left _
  have hns : Summable (fun i : ℕ => ‖f (i + N)‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb hgs
  have htail : |∑' i, f (i + N)| ≤ x ^ (2 * N + 1) * (1 - x ^ 2)⁻¹ := by
    rw [← Real.norm_eq_abs, ← tsum_geometric_of_lt_one hx20 hx2, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hns).trans (Summable.tsum_le_tsum hb hns hgs)
  have e : Real.arctan x - ∑ n ∈ Finset.range N, f n = ∑' i, f (i + N) := by linarith
  rw [e]
  exact htail

/-- 本模块内部：$0.463<\arctan(1/2)<0.464$（级数前七项）。 -/
private theorem s6b2_arctan_half_bounds : 463 / 1000 < Real.arctan (1 / 2) ∧ Real.arctan (1 / 2) < 464 / 1000 := by
  have h := abs_le.1 (s6b2_arctan_series_bound (x := 1 / 2) (by norm_num) (by norm_num) 7)
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith [h.1, h.2]

/-- 本模块内部：$\tanh(\log3/2)=1/2$。 -/
private theorem s6b2_tanh_half_log_three : Real.tanh (Real.log 3 / 2) = 1 / 2 := by
  rw [s6b2_tanh_half_eq, Real.exp_log (by norm_num)]
  norm_num

/-- 锚点：$\tanh(\log3/2)=1/2$，$A_{\log3}(\pi/4)=\arctan(1/2)\approx0.463648$。 -/
theorem aX_log_three_pi_div_four :
    463 / 1000 < aX (Real.log 3) (π / 4) ∧ aX (Real.log 3) (π / 4) < 464 / 1000 := by
  have hc : Real.cot (π / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity)]
  unfold aX
  rw [s6b2_tanh_half_log_three, hc, mul_one]
  exact s6b2_arctan_half_bounds

/-- 锚点：$A_{\log3}(3\pi/4)=-\arctan(1/2)$（$\cot\theta<0$，钉住符号）。 -/
theorem aX_log_three_three_pi_div_four :
    -464 / 1000 < aX (Real.log 3) (3 * π / 4) ∧ aX (Real.log 3) (3 * π / 4) < -463 / 1000 := by
  have hc : Real.cot (3 * π / 4) = -1 := by
    rw [show 3 * π / 4 = π - π / 4 by ring, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_four, Real.sin_pi_div_four, neg_div, div_self (by positivity)]
  have hb := s6b2_arctan_half_bounds
  unfold aX
  rw [s6b2_tanh_half_log_three, hc, show (1 / 2 : ℝ) * -1 = -(1 / 2) by ring, Real.arctan_neg]
  constructor <;> linarith [hb.1, hb.2]

/-- 本模块内部：$0.70<\arctan(\sqrt3/2)<0.72$（$\arctan(\sqrt3/2)=\pi/3-\arctan(\sqrt3/5)$，后者取级数前四项）。 -/
private theorem s6b2_arctan_sqrt_three_div_two :
    70 / 100 < Real.arctan (Real.sqrt 3 / 2) ∧ Real.arctan (Real.sqrt 3 / 2) < 72 / 100 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsb : 1732 / 1000 < Real.sqrt 3 ∧ Real.sqrt 3 < 1733 / 1000 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hadd : Real.arctan (Real.sqrt 3 / 2) + Real.arctan (Real.sqrt 3 / 5) = π / 3 := by
    rw [Real.arctan_add (by nlinarith)]
    have e : (Real.sqrt 3 / 2 + Real.sqrt 3 / 5) / (1 - Real.sqrt 3 / 2 * (Real.sqrt 3 / 5)) =
        Real.tan (π / 3) := by
      rw [Real.tan_pi_div_three]
      have : (1 - Real.sqrt 3 / 2 * (Real.sqrt 3 / 5)) = 7 / 10 := by nlinarith
      rw [this]; ring
    rw [e, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hb := abs_le.1 (s6b2_arctan_series_bound (x := Real.sqrt 3 / 5) (by positivity)
    (by linarith [hsb.2]) 4)
  have hx2 : (Real.sqrt 3 / 5) ^ 2 = 3 / 25 := by rw [div_pow, h3]; norm_num
  have hpow : ∀ n : ℕ, (Real.sqrt 3 / 5) ^ (2 * n + 1) = Real.sqrt 3 / 5 * (3 / 25) ^ n := by
    intro n; rw [pow_succ, pow_mul, hx2]; ring
  simp only [hpow, hx2, Finset.sum_range_succ, Finset.sum_range_zero] at hb
  norm_num at hb
  have hpi := Real.pi_gt_d4
  have hpi' := Real.pi_lt_d4
  constructor <;> nlinarith [hb.1, hb.2, hsb.1, hsb.2]

/-- 锚点：$A_{\log3}(\pi/6)=\arctan(\sqrt3/2)\approx0.713724$。排除 $\cot$ 写成 $\tan$ 的错误（换成 $\tan$ 时值约 $0.281035$）。 -/
theorem aX_log_three_pi_div_six :
    70 / 100 < aX (Real.log 3) (π / 6) ∧ aX (Real.log 3) (π / 6) < 72 / 100 := by
  have hc : Real.cot (π / 6) = Real.sqrt 3 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  unfold aX
  rw [s6b2_tanh_half_log_three, hc, show (1 / 2 : ℝ) * Real.sqrt 3 = Real.sqrt 3 / 2 by ring]
  exact s6b2_arctan_sqrt_three_div_two

/-- 见证：第 460 行的前提可满足：$x=(\pi,\pi,\pi,0)$、$y=(0,0,0,0)$，第四行角为 $0$，总角 $3\pi$。 -/
theorem zero_end_witness :
    AnglesIcc ![π, π, π, 0] ![0, 0, 0, 0] ∧ (![π, π, π, 0] : Fin 4 → ℝ) 3 = 0 ∧
      totalAngle ![π, π, π, 0] ![0, 0, 0, 0] = 3 * π := by
  refine ⟨⟨fun i => ?_, fun j => ?_⟩, by simp, ?_⟩
  · fin_cases i <;> simp [Real.pi_pos.le]
  · fin_cases j <;> simp [Real.pi_pos.le]
  · norm_num [totalAngle, Fin.sum_univ_four] <;> ring

/-! ### 第 466 行：$\rho=0$

原文：「当 $\rho=0$ 时，$E_0=-\frac12\sum_{i,j=1}^4\Lambda(x_i+y_j)$。拆为四个循环匹配，每组四个模 $\pi$ 角和 $w_i$ 之和为 $\pi$ 的整数倍。
在给定总和的紧切片上取极值，非端点坐标必有相同的导数 $-\log(2\sin w)$，故只能取某 $\theta$ 或 $\pi-\theta$。逐对删去互补角不改变
函数和与总和的模 $\pi$ 同余类，余下 $k\in\{2,3,4\}$ 个相等角 $m\pi/k$，逐一核验得 $\sum_{i=1}^4\Lambda(w_i)\le\max\{4\Lambda(\pi/4),3U\}$；
取补角得负和亦受此界控制。利用 $\Lambda(\pi/4)<(1-1/9+1/25)/2$，有 $E_0<93/25$。」 -/

/-- 第 466 行：$E_0=-\frac12\sum_{i,j}\Lambda(x_i+y_j)$。 -/
theorem eRho_zero_eq (x y : Fin 4 → ℝ) : eRho 0 x y = -(1 / 2) * ∑ i, ∑ j, lobachevsky (x i + y j) := by
  have h0 : ∀ t : ℝ, lobachevskyRho 0 t = 0 := fun t => by
    unfold lobachevskyRho
    simp
  unfold eRho
  simp only [h0, Finset.sum_const_zero]
  ring

/-- 第 466 行「拆为四个循环匹配」：$\sum_{i,j}\Lambda(x_i+y_j)=\sum_k\sum_i\Lambda(x_i+y_{i+k})$，每个匹配的角和之和是总角。 -/
theorem sum_lob_eq_sum_matchings (x y : Fin 4 → ℝ) :
    ∑ i, ∑ j, lobachevsky (x i + y j) = ∑ k : Fin 4, ∑ i, lobachevsky (x i + y (i + k)) ∧
      ∀ k : Fin 4, ∑ i, (x i + y (i + k)) = totalAngle x y := by
  refine ⟨?_, fun k => ?_⟩
  · calc ∑ i, ∑ j, lobachevsky (x i + y j)
        = ∑ i, ∑ k : Fin 4, lobachevsky (x i + y (i + k)) :=
          Finset.sum_congr rfl fun i _ =>
            (Equiv.sum_comp (Equiv.addLeft i) (fun j => lobachevsky (x i + y j))).symm
      _ = ∑ k : Fin 4, ∑ i, lobachevsky (x i + y (i + k)) := Finset.sum_comm
  · have h2 : ∑ i, y (i + k) = ∑ j, y j := Equiv.sum_comp (Equiv.addRight k) y
    simp only [totalAngle, Finset.sum_add_distrib, h2]

/-- 常规补全：$\sum_i\Lambda(w_i)$ 在紧切片 `gSlice c` 上取到最大值（切片非空时）。 -/
theorem exists_isMaxOn_sum_lob_slice {c : ℝ} (hc : c ∈ Icc 0 (4 * π)) :
    ∃ w ∈ gSlice c, IsMaxOn (fun v : Fin 4 → ℝ => ∑ i, lobachevsky (v i)) (gSlice c) w := by
  have hne : (gSlice c).Nonempty := by
    refine ⟨fun _ => c / 4, fun i => ⟨by dsimp only; linarith [hc.1],
      by dsimp only; linarith [hc.2, Real.pi_pos]⟩, ?_⟩
    simp only [Fin.sum_univ_four]
    ring
  have hcont : Continuous (fun v : Fin 4 → ℝ => ∑ i, lobachevsky (v i)) :=
    continuous_finsetSum _ fun i _ => continuous_lobachevsky.comp (continuous_apply i)
  exact (isCompact_gSlice c).exists_isMaxOn hne hcont.continuousOn

/-- 本模块内部：两点同和微调的和，形式同 `CurvatureComparison.lean` 中的私有引理 `sum_update_two_aux`。 -/
private theorem s6b1_sum_update_two (g : ℝ → ℝ) (w : Fin 4 → ℝ) {i j : Fin 4} (hij : i ≠ j) (a b : ℝ) :
    ∑ k, g (Function.update (Function.update w i a) j b k) =
      ∑ k, g (w k) - g (w i) - g (w j) + g a + g b := by
  fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_four, Function.update_apply] <;> ring

/-- 本模块内部：最大点处两个内点坐标沿保和方向微调，$\varepsilon\mapsto\Lambda(w_i+\varepsilon)+\Lambda(w_j-\varepsilon)$ 在 $0$ 处局部极大。 -/
private theorem s6b1_isLocalMax_pair {S : ℝ} {w : Fin 4 → ℝ} (hw : w ∈ gSlice S)
    (hmax : IsMaxOn (fun v : Fin 4 → ℝ => ∑ i, lobachevsky (v i)) (gSlice S) w) {i j : Fin 4}
    (hij : i ≠ j) (hi : w i ∈ Set.Ioo 0 π) (hj : w j ∈ Set.Ioo 0 π) :
    IsLocalMax (fun ε => lobachevsky (w i + ε) + lobachevsky (w j - ε)) 0 := by
  have hA : Set.Ioo (-w i) (π - w i) ∈ nhds (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [hi.1]) (by linarith [hi.2])
  have hB : Set.Ioo (w j - π) (w j) ∈ nhds (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [hj.2]) (by linarith [hj.1])
  unfold IsLocalMax IsMaxFilter
  filter_upwards [hA, hB] with ε hε1 hε2
  have hpt : Function.update (Function.update w i (w i + ε)) j (w j - ε) ∈ gSlice S := by
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hkj : k = j
      · rw [hkj, Function.update_self]
        exact ⟨by linarith [hε2.2], by linarith [hε2.1]⟩
      · rw [Function.update_of_ne hkj]
        by_cases hki : k = i
        · rw [hki, Function.update_self]
          exact ⟨by linarith [hε1.1], by linarith [hε1.2]⟩
        · rw [Function.update_of_ne hki]
          exact hw.1 k
    · have hs := s6b1_sum_update_two (fun x => x) w hij (w i + ε) (w j - ε)
      linarith [hw.2]
  have hle : ∑ k, lobachevsky (Function.update (Function.update w i (w i + ε)) j (w j - ε) k) ≤
      ∑ k, lobachevsky (w k) := isMaxOn_iff.mp hmax _ hpt
  have hgs := s6b1_sum_update_two lobachevsky w hij (w i + ε) (w j - ε)
  show lobachevsky (w i + ε) + lobachevsky (w j - ε) ≤ lobachevsky (w i + 0) + lobachevsky (w j - 0)
  rw [add_zero, sub_zero]
  linarith

/-- 第 466 行「非端点坐标必有相同的导数 $-\log(2\sin w)$，故只能取某 $\theta$ 或 $\pi-\theta$」：最大点处任意两个落在 $(0,\pi)$
内的坐标正弦相等。 -/
theorem sin_eq_of_isMaxOn_slice {c : ℝ} {w : Fin 4 → ℝ} (hw : w ∈ gSlice c)
    (hmax : IsMaxOn (fun v : Fin 4 → ℝ => ∑ i, lobachevsky (v i)) (gSlice c) w) {i j : Fin 4}
    (hi : w i ∈ Ioo 0 π) (hj : w j ∈ Ioo 0 π) : Real.sin (w i) = Real.sin (w j) := by
  by_cases hij : i = j
  · rw [hij]
  have hloc := s6b1_isLocalMax_pair hw hmax hij hi hj
  have hpi : 0 < Real.sin (w i) := Real.sin_pos_of_pos_of_lt_pi hi.1 hi.2
  have hpj : 0 < Real.sin (w j) := Real.sin_pos_of_pos_of_lt_pi hj.1 hj.2
  have hfi : HasDerivAt lobachevsky (-Real.log |2 * Real.sin (w i)|) (w i + 0) := by
    rw [add_zero]
    exact hasDerivAt_lobachevsky hpi.ne'
  have hfj : HasDerivAt lobachevsky (-Real.log |2 * Real.sin (w j)|) (w j - 0) := by
    rw [sub_zero]
    exact hasDerivAt_lobachevsky hpj.ne'
  have hd := (hfi.comp_const_add (w i) 0).add (hfj.comp_const_sub (w j) 0)
  have h0 := hloc.hasDerivAt_eq_zero hd
  rw [abs_of_pos (mul_pos two_pos hpi), abs_of_pos (mul_pos two_pos hpj)] at h0
  have hlog : Real.log (2 * Real.sin (w i)) = Real.log (2 * Real.sin (w j)) := by linarith
  have h2 : 2 * Real.sin (w i) = 2 * Real.sin (w j) :=
    Real.log_injOn_pos (Set.mem_Ioi.2 (mul_pos two_pos hpi)) (Set.mem_Ioi.2 (mul_pos two_pos hpj)) hlog
  linarith

/-- 本模块内部：闭区间 $[0,\pi]$ 上不在开区间内的点只能是端点 $0$ 或 $\pi$。 -/
private theorem s6b1_endpoint {x : ℝ} (hx : x ∈ Icc 0 π) (hn : x ∉ Ioo 0 π) : x = 0 ∨ x = π := by
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · exact Or.inl h0.symm
  rcases eq_or_lt_of_le hx.2 with h1 | h1
  · exact Or.inr h1
  exact absurd ⟨h0, h1⟩ hn

/-- 本模块内部：$x,y\in(0,\pi)$ 且 $\sin x=\sin y$ 时 $x=y$ 或 $x=\pi-y$。 -/
private theorem s6b1_eq_or_eq_pi_sub {x y : ℝ} (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π)
    (h : Real.sin x = Real.sin y) : x = y ∨ x = π - y := by
  have hpi := Real.pi_pos
  obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.mp h
  · have h1 : (k : ℝ) < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2, hpi, hk]
    have h2 : (-1 : ℝ) < k := by nlinarith [hx.1, hx.2, hy.1, hy.2, hpi, hk]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    have hk0 : k = 0 := by omega
    left
    rw [hk0] at hk
    norm_num at hk
    linarith
  · have h1 : (k : ℝ) < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2, hpi, hk]
    have h2 : (-1 : ℝ) < k := by nlinarith [hx.1, hx.2, hy.1, hy.2, hpi, hk]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    have hk0 : k = 0 := by omega
    right
    rw [hk0] at hk
    norm_num at hk
    linarith

/-- 第 466 行「逐对删去互补角……余下 $k\in\{2,3,4\}$ 个相等角 $m\pi/k$，逐一核验」：坐标在 $[0,\pi]$ 内、总和是 $\pi$ 的整数倍、
内点坐标正弦两两相等时，$\sum_i\Lambda(w_i)\le\max\{4\Lambda(\pi/4),3U\}$。 -/
theorem sum_lob_le_of_sin_eq {w : Fin 4 → ℝ} (hw : ∀ i, w i ∈ Icc 0 π) (hsum : ∃ n : ℤ, ∑ i, w i = n * π)
    (hsin : ∀ i j, w i ∈ Ioo 0 π → w j ∈ Ioo 0 π → Real.sin (w i) = Real.sin (w j)) :
    ∑ i, lobachevsky (w i) ≤ max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) := by
  obtain ⟨n, hn⟩ := hsum
  have hM0 : 0 ≤ max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) :=
    le_max_of_le_left (by linarith [zero_lt_lobachevsky_pi_div_four])
  by_cases hI : ∃ i0, w i0 ∈ Ioo 0 π
  swap
  · push_neg at hI
    have h0 : ∀ i, lobachevsky (w i) = 0 := by
      intro i
      rcases s6b1_endpoint (hw i) (hI i) with h | h <;> rw [h] <;> simp [lobachevsky_zero, lobachevsky_pi]
    simp only [h0, Finset.sum_const_zero]
    exact hM0
  obtain ⟨i0, hi0⟩ := hI
  -- 取 θ ∈ (0, π/2]，使 sin θ = sin w_{i0}（θ 与 π-θ 同正弦，取较小者）
  obtain ⟨θ, hθI, hθs⟩ : ∃ θ : ℝ, θ ∈ Ioc 0 (π / 2) ∧ Real.sin θ = Real.sin (w i0) := by
    by_cases h : w i0 ≤ π / 2
    · exact ⟨w i0, ⟨hi0.1, h⟩, rfl⟩
    · push_neg at h
      exact ⟨π - w i0, ⟨by linarith [hi0.2], by linarith [hi0.1]⟩, Real.sin_pi_sub _⟩
  have hθ0 : 0 < θ := hθI.1
  have hθπ : θ ≤ π / 2 := hθI.2
  have hθO : θ ∈ Ioo 0 π := ⟨hθ0, by linarith [Real.pi_pos]⟩
  have hLθ : 0 ≤ lobachevsky θ := lobachevsky_nonneg hθ0.le hθπ
  -- 每个坐标 w_i = a_i θ + b_i π，且 Λ(w_i) = a_i Λ(θ)，a_i ≤ 1
  have hclaim : ∀ i, ∃ a b : ℤ, a ≤ 1 ∧ w i = (a : ℝ) * θ + (b : ℝ) * π ∧
      lobachevsky (w i) = (a : ℝ) * lobachevsky θ := by
    intro i
    by_cases hi : w i ∈ Ioo 0 π
    · have hs : Real.sin (w i) = Real.sin θ := (hsin i i0 hi hi0).trans hθs.symm
      rcases s6b1_eq_or_eq_pi_sub hi hθO hs with h | h
      · exact ⟨1, 0, by norm_num, by rw [h]; norm_num, by rw [h]; norm_num⟩
      · refine ⟨-1, 1, by norm_num, ?_, ?_⟩
        · rw [h]; push_cast; ring
        · rw [h, show π - θ = -θ + π by ring, lobachevsky_add_pi, lobachevsky_neg]
          norm_num
    · rcases s6b1_endpoint (hw i) hi with h | h
      · refine ⟨0, 0, by norm_num, ?_, ?_⟩
        · rw [h]; norm_num
        · rw [h, lobachevsky_zero]; norm_num
      · refine ⟨0, 1, by norm_num, ?_, ?_⟩
        · rw [h]; norm_num
        · rw [h, lobachevsky_pi]; norm_num
  choose a b ha hwab hΛ using hclaim
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = ∑ i, a i := ⟨_, rfl⟩
  have hDθ : (D : ℝ) * θ = ((n - ∑ i, b i : ℤ) : ℝ) * π := by
    have h1 : ∑ i, w i = ∑ i, ((a i : ℝ) * θ + (b i : ℝ) * π) :=
      Finset.sum_congr rfl fun i _ => hwab i
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hn] at h1
    have hD' : (D : ℝ) = ∑ i, (a i : ℝ) := by rw [hD, Int.cast_sum]
    rw [hD']
    push_cast
    linarith
  have hΛsum : ∑ i, lobachevsky (w i) = (D : ℝ) * lobachevsky θ := by
    rw [Finset.sum_congr rfl fun i _ => hΛ i, ← Finset.sum_mul, hD, Int.cast_sum]
  rw [hΛsum]
  have hDle : D ≤ 4 := by
    rw [hD]
    simp only [Fin.sum_univ_four]
    linarith [ha 0, ha 1, ha 2, ha 3]
  by_cases hD0 : D ≤ 0
  · have hD0' : (D : ℝ) ≤ 0 := by exact_mod_cast hD0
    nlinarith [hLθ, hD0', hM0]
  have hD1 : 1 ≤ D := by omega
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show (0 : ℤ) < D by omega)
  have hDnn : (0 : ℝ) ≤ D := hDpos.le
  obtain ⟨m, hm⟩ : ∃ m : ℤ, n - ∑ i, b i = m := ⟨_, rfl⟩
  rw [hm] at hDθ
  have hmpos : (0 : ℝ) < m := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos hDpos hθ0, Real.pi_pos]
  have hm2 : 2 * (m : ℝ) ≤ D := by
    nlinarith [mul_nonneg hDnn (sub_nonneg.2 hθπ), Real.pi_pos]
  have hmZ : 0 < m := by exact_mod_cast hmpos
  have hm2Z : 2 * m ≤ D := by exact_mod_cast hm2
  interval_cases D
  · omega
  · have hm1 : m = 1 := by omega
    subst hm1
    have hθv : θ = π / 2 := by push_cast at hDθ; linarith
    rw [hθv, lobachevsky_pi_div_two]
    push_cast
    linarith
  · have hm1 : m = 1 := by omega
    subst hm1
    have hθv : θ = π / 3 := by push_cast at hDθ; linarith
    rw [hθv, lobachevsky_pi_div_three]
    have := le_max_right (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6))
    push_cast
    linarith [lobachevsky_pi_div_six_pos]
  · rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
    · have hθv : θ = π / 4 := by push_cast at hDθ; linarith
      rw [hθv]
      have := le_max_left (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6))
      push_cast
      linarith
    · have hθv : θ = π / 2 := by push_cast at hDθ; linarith
      rw [hθv, lobachevsky_pi_div_two]
      push_cast
      linarith

/-- 本模块内部：$\Lambda$ 对整数倍 $\pi$ 的平移不变。 -/
private theorem s6b1_lob_periodic_int (k : ℤ) (t : ℝ) : lobachevsky (t + k * π) = lobachevsky t :=
  (Function.Periodic.int_mul (show Function.Periodic lobachevsky π from fun s => lobachevsky_add_pi s) k) t

/-- 本模块内部：$[0,\pi]^4$ 内、和为 $\pi$ 的整数倍时的上界。取切片上的最大点，再由候选核验（`sum_lob_le_of_sin_eq`）。 -/
private theorem s6b1_sum_lob_le_box {w : Fin 4 → ℝ} (hw : ∀ i, w i ∈ Icc 0 π)
    (hsum : ∃ n : ℤ, ∑ i, w i = n * π) :
    ∑ i, lobachevsky (w i) ≤ max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) := by
  obtain ⟨n, hn⟩ := hsum
  have hc : ∑ i, w i ∈ Icc (0 : ℝ) (4 * π) := by
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    have h3 := hw 3
    simp only [Fin.sum_univ_four]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  obtain ⟨v, hv, hmax⟩ := exists_isMaxOn_sum_lob_slice hc
  have hvsum : ∃ m : ℤ, ∑ i, v i = m * π := ⟨n, hv.2.trans hn⟩
  have hle := sum_lob_le_of_sin_eq hv.1 hvsum
    (fun i j hi hj => sin_eq_of_isMaxOn_slice hv hmax hi hj)
  have hwmem : w ∈ gSlice (∑ i, w i) := ⟨hw, rfl⟩
  have hcmp : ∑ i, lobachevsky (w i) ≤ ∑ i, lobachevsky (v i) := isMaxOn_iff.mp hmax w hwmem
  exact hcmp.trans hle

/-- 第 466 行：四个实数之和是 $\pi$ 的整数倍时 $\sum_i\Lambda(w_i)\le\max\{4\Lambda(\pi/4),3U\}$（先模 $\pi$ 归约到 $[0,\pi)$）。
随机取样的最大值约 $1.83091$，$4\Lambda(\pi/4)\approx1.83193$。 -/
theorem sum_lob_le_of_sum_mem {w : Fin 4 → ℝ} (hsum : ∃ n : ℤ, ∑ i, w i = n * π) :
    ∑ i, lobachevsky (w i) ≤ max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) := by
  obtain ⟨n, hn⟩ := hsum
  have hpi := Real.pi_pos
  have hfl : ∀ i, ((⌊w i / π⌋ : ℤ) : ℝ) * π ≤ w i ∧ w i < (((⌊w i / π⌋ : ℤ) : ℝ) + 1) * π := by
    intro i
    exact ⟨(le_div_iff₀ hpi).mp (Int.floor_le _), (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one _)⟩
  have hu_mem : ∀ i, w i - ((⌊w i / π⌋ : ℤ) : ℝ) * π ∈ Icc 0 π := by
    intro i
    obtain ⟨h1, h2⟩ := hfl i
    exact ⟨by linarith, by linarith⟩
  have hu_lob : ∀ i, lobachevsky (w i - ((⌊w i / π⌋ : ℤ) : ℝ) * π) = lobachevsky (w i) := by
    intro i
    have h := s6b1_lob_periodic_int (-⌊w i / π⌋) (w i)
    have e : w i - ((⌊w i / π⌋ : ℤ) : ℝ) * π = w i + (((-⌊w i / π⌋ : ℤ)) : ℝ) * π := by
      push_cast
      ring
    rw [e]
    exact h
  have hsu : ∑ i, (w i - ((⌊w i / π⌋ : ℤ) : ℝ) * π) = ((n - ∑ i, ⌊w i / π⌋ : ℤ) : ℝ) * π := by
    rw [Finset.sum_sub_distrib, hn, ← Finset.sum_mul]
    push_cast
    ring
  have hbox : ∑ i, lobachevsky (w i - ((⌊w i / π⌋ : ℤ) : ℝ) * π) ≤
      max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) :=
    s6b1_sum_lob_le_box (w := fun i => w i - ((⌊w i / π⌋ : ℤ) : ℝ) * π) hu_mem
      ⟨n - ∑ i, ⌊w i / π⌋, hsu⟩
  calc ∑ i, lobachevsky (w i) = ∑ i, lobachevsky (w i - ((⌊w i / π⌋ : ℤ) : ℝ) * π) :=
        Finset.sum_congr rfl fun i _ => (hu_lob i).symm
    _ ≤ _ := hbox

/-- 第 466 行「取补角得负和亦受此界控制」：$\Lambda(\pi-w)=-\Lambda(w)$，$\sum(\pi-w_i)$ 仍是 $\pi$ 的整数倍。 -/
theorem neg_sum_lob_le_of_sum_mem {w : Fin 4 → ℝ} (hsum : ∃ n : ℤ, ∑ i, w i = n * π) :
    -∑ i, lobachevsky (w i) ≤ max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) := by
  obtain ⟨n, hn⟩ := hsum
  have hrefl : ∀ t, lobachevsky (π - t) = -lobachevsky t := fun t => by
    rw [show π - t = -t + π by ring, lobachevsky_add_pi, lobachevsky_neg]
  have hs : ∃ m : ℤ, ∑ i, (π - w i) = m * π := by
    refine ⟨4 - n, ?_⟩
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hn]
    push_cast
    ring
  have h : ∑ i, lobachevsky (π - w i) ≤ max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) :=
    sum_lob_le_of_sum_mem (w := fun i => π - w i) hs
  have e : ∑ i, lobachevsky (π - w i) = -∑ i, lobachevsky (w i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hrefl (w i)
  rw [e] at h
  exact h

/-- 本模块内部：$t\mapsto1/(2t+1)^2$ 在 $\mathbb N$ 上不增（交错级数界要求递减）。 -/
private theorem s6b8_antitone_inv_odd_sq :
    Antitone (fun i : ℕ => 1 / (2 * (i : ℝ) + 1) ^ 2) := by
  intro m n hmn
  have hm : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  show 1 / (2 * (n : ℝ) + 1) ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) ^ 2
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- 本模块内部：$2\Lambda(\pi/4)$ 是交错级数 $\sum_k(-1)^k/(2k+1)^2$ 的和。 -/
private theorem s6b8_hasSum_alt_odd_sq :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * (1 / (2 * (k : ℝ) + 1) ^ 2))
      (2 * lobachevsky (π / 4)) := by
  have h := hasSum_lobachevsky_pi_div_four.mul_left 2
  convert h using 1
  funext k
  field_simp

/-- 本模块内部：交错级数截在正项 $1/9^2$（前 5 项）的上界。 -/
private theorem s6b8_two_mul_le_nine :
    2 * lobachevsky (π / 4) ≤ 1 - 1 / 3 ^ 2 + 1 / 5 ^ 2 - 1 / 7 ^ 2 + 1 / 9 ^ 2 := by
  have h := Antitone.tendsto_le_alternating_series s6b8_hasSum_alt_odd_sq.tendsto_sum_nat
    s6b8_antitone_inv_odd_sq 2
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

/-- 第 466 行：$\Lambda(\pi/4)<(1-1/9+1/25)/2$。同一交错级数截在 $1/9^2$ 得
$2\Lambda(\pi/4)\le1-1/9+1/25-1/49+1/81$，由 $-1/49+1/81<0$ 得严格号。
原稿只写了这个界；Mathlib 的交错级数界只给非严格号，严格号多取一对（同第 346 行的先例）。 -/
theorem lobachevsky_pi_div_four_lt_three_terms : lobachevsky (π / 4) < (1 - 1 / 9 + 1 / 25) / 2 := by
  have h := s6b8_two_mul_le_nine
  norm_num at h ⊢
  linarith

/-- 第 466 行：总角为 $3\pi$ 时 $E_0<93/25$（$\max\{8C,6U\}\approx3.6639$）。 -/
theorem eRho_zero_lt {x y : Fin 4 → ℝ} (hS : totalAngle x y = 3 * π) : eRho 0 x y < 93 / 25 := by
  have hk : ∀ k : Fin 4,
      -(max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6))) ≤ ∑ i, lobachevsky (x i + y (i + k)) ∧
      ∑ i, lobachevsky (x i + y (i + k)) ≤ max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) := by
    intro k
    have hsum : ∃ n : ℤ, ∑ i, (x i + y (i + k)) = n * π :=
      ⟨3, by rw [(sum_lob_eq_sum_matchings x y).2 k, hS]; push_cast; ring⟩
    have h1 : -∑ i, lobachevsky (x i + y (i + k)) ≤
        max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) :=
      neg_sum_lob_le_of_sum_mem (w := fun i => x i + y (i + k)) hsum
    have h2 : ∑ i, lobachevsky (x i + y (i + k)) ≤
        max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) :=
      sum_lob_le_of_sum_mem (w := fun i => x i + y (i + k)) hsum
    exact ⟨by linarith, h2⟩
  have hE : eRho 0 x y = -(1 / 2) * ∑ k : Fin 4, ∑ i, lobachevsky (x i + y (i + k)) := by
    rw [eRho_zero_eq, (sum_lob_eq_sum_matchings x y).1]
  have hM2 : 2 * max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) < 93 / 25 := by
    have hC := lobachevsky_pi_div_four_lt_three_terms
    have hU := lobachevsky_pi_div_six_lt
    rcases le_total (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  rw [hE, Fin.sum_univ_four]
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  linarith [h0.1, h1.1, h2.1, h3.1]

/-! ### 第 468 至 471 行：$\mathrm{Li}_2$ 插值

原文：「令 $\rho=3v/4$（$0\le v\le 1$）。对七个自由角的 Fourier 级数逐项减去端点线性插值，因 $v-v^n\ge 0$，以二重对数函数控制得
$E_{3v/4}\le(1-v)E_0+vE_{3/4}+\frac72[v\operatorname{Li}_2(3/4)-\operatorname{Li}_2(3v/4)]$。」 -/

/-- 本模块内部：$\Lambda_\rho(0)=0$（$\sin0=0$）。 -/
private theorem s6b1_lobRho_zero_angle (ρ : ℝ) : lobachevskyRho ρ 0 = 0 := by
  unfold lobachevskyRho
  simp

/-- 本模块内部：$\Lambda_0(t)=0$（径向级数的每项含 $\rho^{n+1}$）。 -/
private theorem s6b1_lobRho_zero_rad (t : ℝ) : lobachevskyRho 0 t = 0 := by
  unfold lobachevskyRho
  simp

/-- 本模块内部：$|a^{n+1}\sin(\cdot)/(n+1)^2|\le a^{n+1}/(n+1)^2$（$0\le a$）。 -/
private theorem s6b1_norm_sin_bound {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (θ : ℝ) :
    ‖a ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ^ 2‖ ≤
      a ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
  have h3 : (0 : ℝ) ≤ a ^ (n + 1) := pow_nonneg ha _
  have hd : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg h3, abs_of_pos hd]
  have hs : |Real.sin (2 * ((n : ℝ) + 1) * θ)| ≤ 1 := Real.abs_sin_le_one _
  have hm : a ^ (n + 1) * |Real.sin (2 * ((n : ℝ) + 1) * θ)| ≤ a ^ (n + 1) := by
    nlinarith
  exact div_le_div_of_nonneg_right hm hd.le

/-- 第 468 行：单个角的插值误差。$\Lambda_{3v/4}(\theta)-v\Lambda_{3/4}(\theta)=\frac12\sum_n(3/4)^n(v^n-v)\sin(2n\theta)/n^2$，
用 $v-v^n\ge0$、$\lvert\sin\rvert\le1$ 控制。 -/
theorem lobachevskyRho_interp_le {v : ℝ} (hv : v ∈ Icc 0 1) (θ : ℝ) :
    lobachevskyRho (3 * v / 4) θ - v * lobachevskyRho (3 / 4) θ ≤
      1 / 2 * (v * dilog (3 / 4) - dilog (3 * v / 4)) := by
  obtain ⟨hv0, hv1⟩ := hv
  have h34 : (0 : ℝ) ≤ 3 * v / 4 := by linarith
  have h34' : 3 * v / 4 < 1 := by linarith
  have hK : Summable (fun n : ℕ => (3 / 4 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) :=
    s6b1_dilog_summable (by norm_num) (by norm_num)
  have hH : Summable (fun n : ℕ => (3 * v / 4) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) :=
    s6b1_dilog_summable h34 h34'
  have hF : Summable (fun n : ℕ =>
      (3 * v / 4) ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ^ 2) :=
    Summable.of_norm_bounded hH (fun n => s6b1_norm_sin_bound h34 n θ)
  have hG : Summable (fun n : ℕ =>
      (3 / 4 : ℝ) ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ^ 2) :=
    Summable.of_norm_bounded hK (fun n => s6b1_norm_sin_bound (by norm_num) n θ)
  have key : ∀ n : ℕ,
      (3 * v / 4) ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ^ 2 -
          v * ((3 / 4 : ℝ) ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ^ 2) ≤
        v * ((3 / 4 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) -
          (3 * v / 4) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
    intro n
    have hu : (3 * v / 4) ^ (n + 1) = (3 / 4 : ℝ) ^ (n + 1) * v ^ (n + 1) := by ring
    have hP : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (n + 1) := by positivity
    have hDi : (0 : ℝ) ≤ (((n : ℝ) + 1) ^ 2)⁻¹ := by positivity
    have hs1 : (0 : ℝ) ≤ Real.sin (2 * ((n : ℝ) + 1) * θ) + 1 := by
      linarith [Real.neg_one_le_sin (2 * ((n : ℝ) + 1) * θ)]
    have huv : v ^ (n + 1) ≤ v := pow_le_of_le_one hv0 hv1 (Nat.succ_ne_zero n)
    have hw : (0 : ℝ) ≤ v - v ^ (n + 1) := by linarith
    rw [hu]
    generalize (3 / 4 : ℝ) ^ (n + 1) = P at hP ⊢
    generalize v ^ (n + 1) = u at hw ⊢
    generalize Real.sin (2 * ((n : ℝ) + 1) * θ) = s at hs1 ⊢
    generalize ((n : ℝ) + 1) ^ 2 = D at hDi ⊢
    simp only [div_eq_mul_inv]
    nlinarith [mul_nonneg (mul_nonneg hP hDi) (mul_nonneg hw hs1)]
  have hsum_le := Summable.tsum_le_tsum key (hF.sub (hG.mul_left v)) ((hK.mul_left v).sub hH)
  have eL : lobachevskyRho (3 * v / 4) θ - v * lobachevskyRho (3 / 4) θ =
      1 / 2 * ∑' n : ℕ, ((3 * v / 4) ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ^ 2 -
          v * ((3 / 4 : ℝ) ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ^ 2)) := by
    rw [Summable.tsum_sub hF (hG.mul_left v), tsum_mul_left]
    unfold lobachevskyRho
    ring
  have eR : 1 / 2 * (v * dilog (3 / 4) - dilog (3 * v / 4)) =
      1 / 2 * ∑' n : ℕ, (v * ((3 / 4 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) -
        (3 * v / 4) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) := by
    rw [Summable.tsum_sub (hK.mul_left v) hH, tsum_mul_left]
    unfold dilog
    ring
  rw [eL, eR]
  exact mul_le_mul_of_nonneg_left hsum_le (by norm_num)

/-- 第 471 行：第四行角为 $0$ 时（$\Lambda_\rho(0)=0$，自由角七个）的插值不等式。 -/
theorem eRho_interp_le {v : ℝ} (hv : v ∈ Icc 0 1) {x y : Fin 4 → ℝ} (hx3 : x 3 = 0) :
    eRho (3 * v / 4) x y ≤
      (1 - v) * eRho 0 x y + v * eRho (3 / 4) x y + 7 / 2 * (v * dilog (3 / 4) - dilog (3 * v / 4)) := by
  have hpt := lobachevskyRho_interp_le hv
  unfold eRho
  simp only [Fin.sum_univ_four, hx3, s6b1_lobRho_zero_angle, s6b1_lobRho_zero_rad, zero_add,
    mul_zero, add_zero]
  linarith [hpt (x 0), hpt (x 1), hpt (x 2), hpt (y 0), hpt (y 1), hpt (y 2), hpt (y 3)]

/-! ### 第 474 至 477 行：切线与仿射端点

原文：「因 $\operatorname{Li}_2$ 在 $[0,3/4]$ 上凸，以 $1/2$ 处切线（斜率 $2\log 2$）作为 $-\operatorname{Li}_2(3v/4)$ 的上界，右端化为 $v$ 的
仿射函数，其最大值仅需检视两个端点」。 -/

/-- $\operatorname{Li}_2'(x)=-\log(1-x)/x$，$0<x<1$。 -/
theorem hasDerivAt_dilog {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt dilog (-Real.log (1 - x) / x) x := by
  set r : ℝ := (1 + x) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hxr : x ∈ Set.Ioo (-r) r := ⟨by linarith, by rw [hr]; linarith⟩
  have hu : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0.le hr1
  have hderiv : HasDerivAt (fun z => ∑' n : ℕ, z ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
      (∑' n : ℕ, x ^ n / ((n : ℝ) + 1)) x := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-r) r)
      (g := fun (n : ℕ) (z : ℝ) => z ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
      (g' := fun (n : ℕ) (z : ℝ) => z ^ n / ((n : ℝ) + 1))
      (u := fun n : ℕ => r ^ n) hu isOpen_Ioo isPreconnected_Ioo
      (fun n z _ => ?_) (fun n z hz => ?_) (y₀ := 0) ⟨by linarith, hr0⟩ ?_ hxr
    · have hd := (hasDerivAt_pow (n + 1) z).div_const (((n : ℝ) + 1) ^ 2)
      convert hd using 1
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp
    · have hz' : |z| ≤ r := abs_le.2 ⟨hz.1.le, hz.2.le⟩
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hpow : |z| ^ n ≤ r ^ n := by gcongr
      exact (div_le_self (pow_nonneg (abs_nonneg z) n) hn1).trans hpow
    · simp
  have hval : ∑' n : ℕ, x ^ n / ((n : ℝ) + 1) = -Real.log (1 - x) / x := by
    have hS := (Real.hasSum_pow_div_log_of_abs_lt_one (x := x)
      (by rw [abs_of_pos h0]; exact h1)).div_const x
    rw [← hS.tsum_eq]
    congr 1
    funext n
    have hx0 : x ≠ 0 := h0.ne'
    field_simp
    ring
  rw [← hval]
  exact hderiv

/-- 第 474 行：$\operatorname{Li}_2$ 在 $[0,3/4]$ 上凸。 -/
theorem convexOn_dilog : ConvexOn ℝ (Icc 0 (3 / 4)) dilog := by
  refine ⟨convex_Icc 0 (3 / 4), fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hxy : a * x + b * y ∈ Icc (0 : ℝ) (3 / 4) := (convex_Icc 0 (3 / 4)) hx hy ha hb hab
  unfold dilog
  have hL := s6b1_dilog_summable hxy.1 (by linarith [hxy.2])
  have hX := s6b1_dilog_summable hx.1 (by linarith [hx.2])
  have hY := s6b1_dilog_summable hy.1 (by linarith [hy.2])
  have hterm : ∀ n : ℕ, (a * x + b * y) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 ≤
      a * (x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) + b * (y ^ (n + 1) / ((n : ℝ) + 1) ^ 2) := by
    intro n
    have hc := (convexOn_pow (n + 1)).2 (Set.mem_Ici.2 hx.1) (Set.mem_Ici.2 hy.1) ha hb hab
    simp only [smul_eq_mul] at hc
    have hd : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    have e : a * (x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) + b * (y ^ (n + 1) / ((n : ℝ) + 1) ^ 2) =
        (a * x ^ (n + 1) + b * y ^ (n + 1)) / ((n : ℝ) + 1) ^ 2 := by
      ring
    rw [e]
    exact div_le_div_of_nonneg_right hc hd.le
  calc ∑' n : ℕ, (a * x + b * y) ^ (n + 1) / ((n : ℝ) + 1) ^ 2
      ≤ ∑' n : ℕ, (a * (x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) + b * (y ^ (n + 1) / ((n : ℝ) + 1) ^ 2)) :=
        Summable.tsum_le_tsum hterm hL ((hX.mul_left a).add (hY.mul_left b))
    _ = a * ∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 + b * ∑' n : ℕ, y ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
        rw [Summable.tsum_add (hX.mul_left a) (hY.mul_left b), tsum_mul_left, tsum_mul_left]

/-- 第 474 行：$1/2$ 处切线的斜率 $-\log(1/2)/(1/2)=2\log2$。 -/
theorem dilog_slope_half : -Real.log (1 - 1 / 2) / (1 / 2) = 2 * Real.log 2 := by
  have h : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
  rw [h, Real.log_inv]
  ring

/-- 第 474 行：$[0,3/4]$ 上 $\operatorname{Li}_2(x)\ge\operatorname{Li}_2(1/2)+2\log2\,(x-1/2)$。 -/
theorem dilog_tangent_le {x : ℝ} (hx : x ∈ Icc 0 (3 / 4)) :
    dilog (1 / 2) + 2 * Real.log 2 * (x - 1 / 2) ≤ dilog x := by
  have hd : HasDerivAt dilog (2 * Real.log 2) (1 / 2) := by
    rw [← dilog_slope_half]
    exact hasDerivAt_dilog (by norm_num) (by norm_num)
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (3 / 4) := ⟨by norm_num, by norm_num⟩
  rcases lt_trichotomy x (1 / 2) with h | h | h
  · have hs := convexOn_dilog.slope_le_of_hasDerivAt hx hm h hd
    rw [slope_def_field] at hs
    have hpos : (0 : ℝ) < 1 / 2 - x := by linarith
    rw [div_le_iff₀ hpos] at hs
    nlinarith
  · rw [h]
    linarith
  · have hs := convexOn_dilog.le_slope_of_hasDerivAt hm hx h hd
    rw [slope_def_field] at hs
    have hpos : (0 : ℝ) < x - 1 / 2 := by linarith
    rw [le_div_iff₀ hpos] at hs
    nlinarith

/-- 第 477 行：右端化为仿射函数后，在 $v\in[0,1]$ 上不超过两个端点值的较大者。 -/
theorem eRho_low_le_max {v : ℝ} (hv : v ∈ Icc 0 1) {x y : Fin 4 → ℝ} (hx3 : x 3 = 0) :
    eRho (3 * v / 4) x y ≤
      max (eRho 0 x y + 7 / 2 * (Real.log 2 - dilog (1 / 2)))
        (eRho (3 / 4) x y + 7 / 2 * (dilog (3 / 4) - dilog (1 / 2) - 1 / 2 * Real.log 2)) := by
  obtain ⟨hv0, hv1⟩ := hv
  have hI := eRho_interp_le (y := y) ⟨hv0, hv1⟩ hx3
  have hT : dilog (1 / 2) + 2 * Real.log 2 * (3 * v / 4 - 1 / 2) ≤ dilog (3 * v / 4) :=
    dilog_tangent_le ⟨by linarith, by linarith⟩
  have hm0 := le_max_left (eRho 0 x y + 7 / 2 * (Real.log 2 - dilog (1 / 2)))
    (eRho (3 / 4) x y + 7 / 2 * (dilog (3 / 4) - dilog (1 / 2) - 1 / 2 * Real.log 2))
  have hm1 := le_max_right (eRho 0 x y + 7 / 2 * (Real.log 2 - dilog (1 / 2)))
    (eRho (3 / 4) x y + 7 / 2 * (dilog (3 / 4) - dilog (1 / 2) - 1 / 2 * Real.log 2))
  nlinarith [mul_le_mul_of_nonneg_left hm0 (sub_nonneg.2 hv1), mul_le_mul_of_nonneg_left hm1 hv0]

/-! ### 第 480 行：$E_{3/4}$ 与三个有理界

原文：「由第 7 节引理 7.1 按列展开知 $E_{3/4}<79/20$。再取有限级数：$\operatorname{Li}_2(1/2)$ 取前七项得 $>582/1000$；
$\operatorname{Li}_2(3/4)$ 取前十项加尾项界 $(3/4)^{11}/[11^2(1-3/4)]$ 得 $<979/1000$；由 $\log 2=2\sum_{j\ge 0}3^{-2j-1}/(2j+1)$ 取前四项加
几何余项得 $693/1000<\log 2<694/1000$。两仿射端点依次小于 $93/25+7(694-582)/2000$ 与 $79/20+7(2\cdot 979-2\cdot 582-693)/4000$，均严格小于
$413/100<C_*$。」 -/

/-- 第 480 行「按列展开」：第四行角为 $0$ 时 $E_\rho=\frac1{12}\sum_{i\le3,j\le4}F_\rho(x_i,y_j)$（不用总角）。 -/
theorem eRho_eq_avg_fRho (ρ : ℝ) {x y : Fin 4 → ℝ} (hx3 : x 3 = 0) :
    eRho ρ x y = 1 / 12 * ∑ i : Fin 3, ∑ j : Fin 4, fRho ρ (x i.castSucc) (y j) := by
  have e0 : Fin.castSucc (0 : Fin 3) = (0 : Fin 4) := rfl
  have e1 : Fin.castSucc (1 : Fin 3) = (1 : Fin 4) := rfl
  have e2 : Fin.castSucc (2 : Fin 3) = (2 : Fin 4) := rfl
  unfold eRho fRho
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, e0, e1, e2, hx3, s6b1_lobRho_zero_angle, zero_add]
  ring

/-- 第 480 行：$E_{3/4}<79/20$（由引理 7.1）。 -/
theorem eRho_three_quarters_lt {x y : Fin 4 → ℝ} (hxy : AnglesIcc x y) (hx3 : x 3 = 0) :
    eRho (3 / 4) x y < 79 / 20 := by
  have hb : ∀ i : Fin 3, ∀ j : Fin 4, fRho (3 / 4) (x i.castSucc) (y j) < 79 / 20 := fun i j =>
    (le_abs_self _).trans_lt (lemma_7_1 (hxy.1 i.castSucc) (hxy.2 j))
  rw [eRho_eq_avg_fRho (3 / 4) hx3]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]
  linarith [hb 0 0, hb 0 1, hb 0 2, hb 0 3, hb 1 0, hb 1 1, hb 1 2, hb 1 3,
    hb 2 0, hb 2 1, hb 2 2, hb 2 3]

/-- 第 480 行：$\operatorname{Li}_2(1/2)$ 不小于前七项之和（各项为正）。 -/
theorem dilog_half_ge_partial :
    ∑ n ∈ Finset.range 7, (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 ≤ dilog (1 / 2) := by
  exact Summable.sum_le_tsum _ (fun n _ => div_nonneg (pow_nonneg (by norm_num) _) (by positivity))
    (s6b1_dilog_summable (by norm_num) (by norm_num))

/-- 第 480 行：$\operatorname{Li}_2(1/2)>582/1000$（前七项之和约 $0.582139$，真值约 $0.582241$）。 -/
theorem dilog_half_gt : 582 / 1000 < dilog (1 / 2) := by
  have h := dilog_half_ge_partial
  have hfin : (582 / 1000 : ℝ) < ∑ n ∈ Finset.range 7, (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- 第 480 行：$\operatorname{Li}_2(3/4)$ 不超过前十项加尾项界 $(3/4)^{11}/[11^2(1-3/4)]$。 -/
theorem dilog_three_quarters_le_partial :
    dilog (3 / 4) ≤ ∑ n ∈ Finset.range 10, (3 / 4 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 +
      (3 / 4 : ℝ) ^ 11 / (11 ^ 2 * (1 - 3 / 4)) := by
  have hs := s6b1_dilog_summable (x := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hsplit : ∑ n ∈ Finset.range 10, (3 / 4 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 +
      ∑' i : ℕ, (3 / 4 : ℝ) ^ (i + 10 + 1) / (((i + 10 : ℕ) : ℝ) + 1) ^ 2 = dilog (3 / 4) :=
    hs.sum_add_tsum_nat_add 10
  have htail := s6b1_dilog_tail (x := (3 / 4 : ℝ)) (by norm_num) (by norm_num) 10
  have htb : (3 / 4 : ℝ) ^ (10 + 1) / (((10 : ℕ) : ℝ) + 1) ^ 2 * (1 - 3 / 4)⁻¹ =
      (3 / 4 : ℝ) ^ 11 / (11 ^ 2 * (1 - 3 / 4)) := by
    norm_num
  linarith

/-- 第 480 行：$\operatorname{Li}_2(3/4)<979/1000$（前十项加尾项约 $0.978886$，真值约 $0.978469$）。 -/
theorem dilog_three_quarters_lt : dilog (3 / 4) < 979 / 1000 := by
  have h := dilog_three_quarters_le_partial
  have hfin : ∑ n ∈ Finset.range 10, (3 / 4 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 +
      (3 / 4 : ℝ) ^ 11 / (11 ^ 2 * (1 - 3 / 4)) < 979 / 1000 := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- 第 480 行：$\log2=2\sum_{j\ge0}3^{-2j-1}/(2j+1)$。 -/
theorem hasSum_log_two :
    HasSum (fun j : ℕ => 2 * ((1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1))) (Real.log 2) := by
  have h := Real.hasSum_log_one_add_inv (a := (1 : ℝ)) one_pos
  have e1 : (1 : ℝ) + (1 : ℝ)⁻¹ = 2 := by norm_num
  rw [e1] at h
  convert h using 1
  funext j
  ring

/-- 第 480 行：取前四项加几何余项。余项 $2\sum_{j\ge4}3^{-2j-1}/(2j+1)\le2\cdot\frac{3^{-9}}{9}\cdot\frac{1}{1-1/9}$。 -/
theorem log_two_partial_bounds :
    2 * ∑ j ∈ Finset.range 4, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) ≤ Real.log 2 ∧
      Real.log 2 ≤ 2 * ∑ j ∈ Finset.range 4, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) +
        2 * ((1 / 3 : ℝ) ^ 9 / 9 / (1 - 1 / 9)) := by
  have hfac : 2 * ∑ j ∈ Finset.range 4, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) =
      ∑ j ∈ Finset.range 4, 2 * ((1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) := by
    rw [Finset.mul_sum]
  have hnn : ∀ j : ℕ, 0 ≤ 2 * ((1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) :=
    fun j => by positivity
  have hL := sum_le_hasSum (Finset.range 4) (fun j _ => hnn j) hasSum_log_two
  have ht := (hasSum_nat_add_iff' 4).mpr hasSum_log_two
  have hgeo := (hasSum_geometric_of_lt_one (r := (1 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (2 * ((1 / 3 : ℝ) ^ 9 / 9))
  have hle : ∀ n : ℕ, 2 * ((1 / 3 : ℝ) ^ (2 * (n + 4) + 1) / (2 * ((n + 4 : ℕ) : ℝ) + 1)) ≤
      2 * ((1 / 3 : ℝ) ^ 9 / 9) * (1 / 9 : ℝ) ^ n := by
    intro n
    have hp : (1 / 3 : ℝ) ^ (2 * (n + 4) + 1) = (1 / 3 : ℝ) ^ 9 * (1 / 9 : ℝ) ^ n := by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, ← pow_mul, ← pow_add]
      congr 1
      ring
    have hden : (9 : ℝ) ≤ 2 * ((n + 4 : ℕ) : ℝ) + 1 := by
      push_cast
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hpos : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ 9 * (1 / 9 : ℝ) ^ n := by positivity
    have key : (1 / 3 : ℝ) ^ 9 * (1 / 9 : ℝ) ^ n / (2 * ((n + 4 : ℕ) : ℝ) + 1) ≤
        (1 / 3 : ℝ) ^ 9 * (1 / 9 : ℝ) ^ n / 9 :=
      div_le_div_of_nonneg_left hpos (by norm_num) hden
    rw [hp]
    linarith [key]
  have hT := hasSum_le hle ht hgeo
  have hval : 2 * ((1 / 3 : ℝ) ^ 9 / 9) * (1 - 1 / 9)⁻¹ = 2 * ((1 / 3 : ℝ) ^ 9 / 9 / (1 - 1 / 9)) := by
    ring
  rw [hfac]
  constructor
  · linarith [hL]
  · linarith [hT, hval]

/-- 第 480 行：$693/1000<\log2<694/1000$。 -/
theorem log_two_bounds_series : 693 / 1000 < Real.log 2 ∧ Real.log 2 < 694 / 1000 := by
  obtain ⟨hl, hu⟩ := log_two_partial_bounds
  have hfin : (693 / 1000 : ℝ) < 2 * ∑ j ∈ Finset.range 4, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) ∧
      2 * ∑ j ∈ Finset.range 4, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) +
        2 * ((1 / 3 : ℝ) ^ 9 / 9 / (1 - 1 / 9)) < 694 / 1000 := by
    norm_num [Finset.sum_range_succ]
  constructor
  · linarith [hfin.1]
  · linarith [hfin.2]

/-- 第 480 行：两个仿射端点的数值上界 $4.112$ 与 $4.12675$ 都小于 $413/100$。 -/
theorem low_endpoint_nums :
    (93 / 25 : ℝ) + 7 * (694 - 582) / 2000 < 413 / 100 ∧
      (79 / 20 : ℝ) + 7 * (2 * 979 - 2 * 582 - 693) / 4000 < 413 / 100 := by
  constructor <;> norm_num

/-- 第 480 行的结论：低径向段 $\rho\in[0,3/4]$ 上 $E_\rho<413/100$。 -/
theorem eRho_low_lt {ρ : ℝ} (hρ : ρ ∈ Icc 0 (3 / 4)) {x y : Fin 4 → ℝ} (hxy : AnglesIcc x y) (hx3 : x 3 = 0)
    (hS : totalAngle x y = 3 * π) : eRho ρ x y < 413 / 100 := by
  obtain ⟨hρ0, hρ1⟩ := hρ
  have hv01 : (4 * ρ / 3) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmain := eRho_low_le_max (y := y) hv01 hx3
  have e : 3 * (4 * ρ / 3) / 4 = ρ := by ring
  rw [e] at hmain
  have h0 := eRho_zero_lt hS
  have h34 := eRho_three_quarters_lt hxy hx3
  have hb := log_two_bounds_series
  have hL12 := dilog_half_gt
  have hL34 := dilog_three_quarters_lt
  have hnum := low_endpoint_nums
  have hA0 : eRho 0 x y + 7 / 2 * (Real.log 2 - dilog (1 / 2)) < 413 / 100 := by
    linarith [hb.2, hL12, hnum.1]
  have hA1 : eRho (3 / 4) x y + 7 / 2 * (dilog (3 / 4) - dilog (1 / 2) - 1 / 2 * Real.log 2) < 413 / 100 := by
    linarith [hb.1, hL34, hL12, hnum.2, h34]
  exact lt_of_le_of_lt hmain (max_lt hA0 hA1)

/-! ### 第 482 至 498 行：高径向段的改写

原文：「令 $D=-\log\rho\in[0,\log(4/3))\subset[0,29/100)$，取倾斜系数 $\lambda=-u+D/2<0$。由总角为 $3\pi$，可将 $E_\rho$ 精确表为十二项平均
$E_\rho=\frac{1}{12}\sum_{i=1}^3\sum_{j=1}^4 G_\rho(x_i,y_j)$……特别地 $G_1=G$。对 $0<\theta<\pi$ 置 $A_x(\theta)=\arctan(\tanh(x/2)\cot\theta)$。将径向
导数恒等式 $2w\partial_w\Lambda_w(\theta)=\pi/2-\theta-A_{-\log w}(\theta)$ 从 $\rho$ 积分至 $1$，并代入 $\lambda=-u+D/2$ 消去 $s,t$ 的线性项，得
$G_\rho(s,t)-G(s,t)=-\frac{\pi D}{4}+\frac12\int_0^D[3A_x(s)+4A_x(t)]\,dx$。」

原稿写 $D\in[0,\log(4/3))$，但 $\rho=3/4$ 时 $D=\log(4/3)$；下面写成闭区间，不影响 $D<29/100$。 -/

/-- 第 482 行：$\log(4/3)<29/100$（约 $0.287682$）。 -/
theorem log_four_thirds_lt_29 : Real.log (4 / 3) < 29 / 100 := by
  linarith [s6b2_log_four_thirds_bounds.2]

/-- 第 482 行：$\rho\in[3/4,1]$ 时 $0\le D\le\log(4/3)$。 -/
theorem neg_log_mem {ρ : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) : -Real.log ρ ∈ Icc 0 (Real.log (4 / 3)) := by
  obtain ⟨h0, h1⟩ := hρ
  have hρ0 : 0 < ρ := by linarith
  have hl : Real.log (3 / 4) ≤ Real.log ρ := Real.log_le_log (by norm_num) h0
  have hlog : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3) := by
    rw [← Real.log_inv]; norm_num
  exact ⟨by linarith [Real.log_nonpos hρ0.le h1], by linarith⟩

/-- 第 482 行：$\lambda=-u+D/2<0$。 -/
theorem highTilt_neg {ρ : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) : highTilt ρ < 0 := by
  have h := (neg_log_mem hρ).2
  have h29 := log_four_thirds_lt_29
  unfold highTilt uConst
  linarith

/-- 第 485 行：第四行角为 $0$、总角 $3\pi$ 时 $E_\rho=\frac1{12}\sum_{i\le3,j\le4}G_\rho(x_i,y_j)$（倾斜项的平均为 $0$）。 -/
theorem eRho_eq_avg_gRho (ρ : ℝ) {x y : Fin 4 → ℝ} (hx3 : x 3 = 0) (hS : totalAngle x y = 3 * π) :
    eRho ρ x y = 1 / 12 * ∑ i : Fin 3, ∑ j : Fin 4, gRho ρ (x i.castSucc) (y j) := by
  have e0 : Fin.castSucc (0 : Fin 3) = (0 : Fin 4) := rfl
  have e1 : Fin.castSucc (1 : Fin 3) = (1 : Fin 4) := rfl
  have e2 : Fin.castSucc (2 : Fin 3) = (2 : Fin 4) := rfl
  rw [eRho_eq_avg_fRho ρ hx3]
  unfold totalAngle at hS
  simp only [Fin.sum_univ_four, hx3] at hS
  unfold gRho
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, e0, e1, e2]
  linear_combination (highTilt ρ) * hS

/-- 第 494 行「径向导数恒等式」：$0<w<1$、$0<\theta<\pi$ 时 $2w\,\partial_w\Lambda_w(\theta)=\pi/2-\theta-A_{-\log w}(\theta)$
（导数见 `hasDerivAt_lobachevskyRho_radial`）。原稿没有给推导。 -/
theorem two_mul_lobRhoRadial_eq {w θ : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hθ : θ ∈ Ioo 0 π) :
    2 * w * lobRhoRadial w θ = π / 2 - θ - aX (-Real.log w) θ := by
  exact s6b2_two_mul_lobRhoRadial hw0 hw1 hθ

/-- 第 497 行：$\rho\in[3/4,1]$、$s,t\in(0,\pi)$ 时 $G_\rho(s,t)-G(s,t)=-\pi D/4+\frac12\int_0^D[3A_x(s)+4A_x(t)]\,dx$。 -/
theorem gRho_sub_GFn {ρ s t : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) (hs : s ∈ Ioo 0 π) (ht : t ∈ Ioo 0 π) :
    gRho ρ s t - GFn s t =
      -(π * -Real.log ρ) / 4 + 1 / 2 * ∫ x in (0 : ℝ)..(-Real.log ρ), (3 * aX x s + 4 * aX x t) := by
  exact s6b2_gRho_sub_GFn (by linarith [hρ.1]) hρ.2 hs ht

/-! ### 第 500 至 504 行：四个区域

原文：「利用 $A_x(\theta)\le\min(\pi/2,(\cot\theta)_+ x/2)$ 分区域估计（端点由连续性覆盖）」。四个区域覆盖 $[0,\pi]^2$：
$s,t\le\pi/4$；$s,t\ge\pi/12$ 且至少一角不小于 $\pi/4$；$s\le\pi/12$ 且 $t\ge\pi/4$；$t\le\pi/12$ 且 $s\ge\pi/4$。 -/

/-- 第 500 行：$x\ge0$、$0<\theta<\pi$ 时 $A_x(\theta)\le\min(\pi/2,(\cot\theta)_+x/2)$。
前提 $0<\theta<\pi$ 照原稿 $A_x$ 的定义域写；证明用不到它（Lean 的 `Real.cot` 对任意 $\theta$ 有定义，两个界都照样成立）。 -/
theorem aX_le {x θ : ℝ} (hx : 0 ≤ x) (hθ : θ ∈ Ioo 0 π) :
    aX x θ ≤ min (π / 2) (max (Real.cot θ) 0 * x / 2) := by
  have _ := hθ
  have hτ0 := s6b2_tanh_half_nonneg hx
  have hτ1 := s6b2_tanh_half_le hx
  unfold aX
  refine le_min (Real.arctan_lt_pi_div_two _).le ?_
  rcases le_or_gt (Real.cot θ) 0 with hc | hc
  · rw [max_eq_right hc, zero_mul, zero_div]
    exact Real.arctan_le_zero.2 (mul_nonpos_of_nonneg_of_nonpos hτ0 hc)
  · rw [max_eq_left hc.le]
    calc Real.arctan (Real.tanh (x / 2) * Real.cot θ) ≤ Real.tanh (x / 2) * Real.cot θ :=
          Real.arctan_le_self (mul_nonneg hτ0 hc.le)
      _ ≤ Real.cot θ * x / 2 := by nlinarith

/-- 本模块内部：$(\rho,t)\mapsto\Lambda_\rho(t)$ 在 $[0,1]\times\mathbb R$ 上连续（$M$ 判别法，第 $n$ 项受控于 $1/n^2$）。 -/
private theorem s6b2_continuousOn_lobRho :
    ContinuousOn (fun p : ℝ × ℝ => lobachevskyRho p.1 p.2) (Icc 0 1 ×ˢ univ) := by
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine h.congr fun n => ?_
    push_cast
    ring
  have hb : ∀ (n : ℕ) (p : ℝ × ℝ), p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      ‖p.1 ^ (n + 1) * Real.sin (2 * (n + 1) * p.2) / ((n : ℝ) + 1) ^ 2‖ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
    rintro n p ⟨⟨h0, h1⟩, -⟩
    have hp : |p.1 ^ (n + 1)| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg h0 _)]; exact pow_le_one₀ h0 h1
    have hs := Real.abs_sin_le_one (2 * (n + 1) * p.2)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2)]
    gcongr
    nlinarith [abs_nonneg (p.1 ^ (n + 1)), abs_nonneg (Real.sin (2 * (n + 1) * p.2))]
  have hcn : ∀ n : ℕ, Continuous fun p : ℝ × ℝ =>
      p.1 ^ (n + 1) * Real.sin (2 * (n + 1) * p.2) / ((n : ℝ) + 1) ^ 2 := fun n =>
    ((continuous_fst.pow _).mul (Real.continuous_sin.comp (continuous_const.mul continuous_snd))).div_const _
  have hc := continuousOn_tsum (fun n => (hcn n).continuousOn) hsum hb
  exact continuousOn_const.mul hc

/-- 本模块内部：$0\le\rho\le1$ 时 $t\mapsto\Lambda_\rho(t)$ 连续。 -/
private theorem s6b2_continuous_lobRho {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    Continuous (fun t => lobachevskyRho ρ t) :=
  s6b2_continuousOn_lobRho.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨⟨h0, h1⟩, mem_univ _⟩)

/-- 第 500 行「端点由连续性覆盖」：$G_\rho$ 对 $(s,t)$ 连续。 -/
theorem continuous_gRho_pair {ρ : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) :
    Continuous (fun p : ℝ × ℝ => gRho ρ p.1 p.2) := by
  have hL := s6b2_continuous_lobRho (by linarith [hρ.1]) hρ.2
  have hΛ := continuous_lobachevsky
  unfold gRho fRho
  fun_prop

/-- 第 501 行：$s,t\le\pi/4$ 时倾斜项非正（$\lambda<0$、$3s+4t-3\pi<0$）。 -/
theorem highTilt_term_nonpos {ρ s t : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) (hs : s ∈ Icc 0 (π / 4))
    (ht : t ∈ Icc 0 (π / 4)) : -(highTilt ρ * (3 * s + 4 * t - 3 * π)) ≤ 0 := by
  have hl := highTilt_neg hρ
  have hp := Real.pi_pos
  have hneg : 3 * s + 4 * t - 3 * π < 0 := by linarith [hs.2, ht.2]
  nlinarith

/-- 第 501 行：$s,t\le\pi/4$ 时 $G_\rho\le7U$（$\Lambda(t),\Lambda(s+t)\ge0$，$\Lambda_\rho\le\Lambda_+\le U$）。 -/
theorem gRho_le_case_low {ρ s t : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) (hs : s ∈ Icc 0 (π / 4))
    (ht : t ∈ Icc 0 (π / 4)) : gRho ρ s t ≤ 7 * lobachevsky (π / 6) := by
  obtain ⟨h0, h1⟩ := hρ
  have hU := lobachevsky_pi_div_six_pos
  have hp := Real.pi_pos
  have hle : ∀ x : ℝ, lobachevskyRho ρ x ≤ lobachevsky (π / 6) := fun x =>
    (lobachevskyRho_le_lobPlus (by linarith) h1 x).trans
      (max_le ((le_abs_self _).trans (abs_lobachevsky_le x)) hU.le)
  have ht0 : 0 ≤ lobachevsky t := lobachevsky_nonneg ht.1 (by linarith [ht.2])
  have hst : 0 ≤ lobachevsky (s + t) := lobachevsky_nonneg (by linarith [hs.1, ht.1])
    (by linarith [hs.2, ht.2])
  have htilt := highTilt_term_nonpos ⟨h0, h1⟩ hs ht
  unfold gRho fRho
  linarith [hle s, hle t]

/-- 第 501 行：$7U<4.13$（约 $3.5523$）。 -/
theorem seven_U_lt : 7 * lobachevsky (π / 6) < 413 / 100 := by
  linarith [lobachevsky_pi_div_six_lt]

/-- 第 502 行：$\cot(\pi/12)=2+\sqrt3$。 -/
theorem cot_pi_div_twelve : Real.cot (π / 12) = 2 + Real.sqrt 3 := by
  set a := π / 12 with ha
  have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h1 : 2 * Real.sin a * Real.cos a = 1 / 2 := by
    rw [← Real.sin_two_mul, ha, show 2 * (π / 12) = π / 6 by ring, Real.sin_pi_div_six]
  have h2 : 2 * Real.cos a ^ 2 - 1 = Real.sqrt 3 / 2 := by
    rw [← Real.cos_two_mul, ha, show 2 * (π / 12) = π / 6 by ring, Real.cos_pi_div_six]
  rw [Real.cot_eq_cos_div_sin, div_eq_iff hs.ne']
  refine mul_left_cancel₀ (show 2 * Real.cos a ≠ 0 by positivity) ?_
  linear_combination h2 - (2 + Real.sqrt 3) * h1

/-- 本模块内部：$\cot\pi=0$（Lean 的约定值，$\sin\pi=0$）。 -/
private theorem s6b2_cot_pi : Real.cot π = 0 := by
  rw [Real.cot_eq_cos_div_sin, Real.sin_pi, div_zero]

/-- 本模块内部：$x\ge0$、$0<\theta\le\pi$、$c\ge0$ 且 $\theta<\pi$ 时 $\cot\theta\le c$，则 $A_x(\theta)\le cx/2$（由 `aX_le`；
$\theta=\pi$ 时 $A_x(\pi)=0$）。 -/
private theorem s6b2_aX_le_lin {x θ c : ℝ} (hx : 0 ≤ x) (hθ0 : 0 < θ) (hθ1 : θ ≤ π) (hc : 0 ≤ c)
    (hcot : θ < π → Real.cot θ ≤ c) : aX x θ ≤ c * x / 2 := by
  rcases hθ1.lt_or_eq with hlt | heq
  · refine (aX_le hx ⟨hθ0, hlt⟩).trans ((min_le_right _ _).trans ?_)
    have := mul_le_mul_of_nonneg_right (max_le (hcot hlt) hc) hx
    linarith
  · rw [heq]
    unfold aX
    rw [s6b2_cot_pi, mul_zero, Real.arctan_zero]
    positivity

/-- 本模块内部：$\theta\in[\pi/12,\pi]$ 时 $A_x(\theta)\le(2+\sqrt3)x/2$（$\cot$ 递减，$\cot(\pi/12)=2+\sqrt3$）。 -/
private theorem s6b2_aX_le_twelfth {x θ : ℝ} (hx : 0 ≤ x) (hθ : θ ∈ Icc (π / 12) π) :
    aX x θ ≤ (2 + Real.sqrt 3) * x / 2 := by
  have hp := Real.pi_pos
  refine s6b2_aX_le_lin hx (by linarith [hθ.1]) hθ.2 (by positivity) fun hlt => ?_
  rcases hθ.1.lt_or_eq with h | h
  · exact (s5b_cot_lt_cot (by positivity) h hlt).le.trans_eq cot_pi_div_twelve
  · rw [← h, cot_pi_div_twelve]

/-- 本模块内部：$\theta\in[\pi/4,\pi]$ 时 $A_x(\theta)\le x/2$（$\cot(\pi/4)=1$）。 -/
private theorem s6b2_aX_le_quarter {x θ : ℝ} (hx : 0 ≤ x) (hθ : θ ∈ Icc (π / 4) π) :
    aX x θ ≤ 1 * x / 2 := by
  have hp := Real.pi_pos
  have hc : Real.cot (π / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity)]
  refine s6b2_aX_le_lin hx (by linarith [hθ.1]) hθ.2 (by norm_num) fun hlt => ?_
  rcases hθ.1.lt_or_eq with h | h
  · exact (s5b_cot_lt_cot (by positivity) h hlt).le.trans_eq hc
  · rw [← h, hc]

/-- 本模块内部：$[0,D]$ 上 $A_x(\theta)\le cx/2$ 时 $\int_0^DA_x(\theta)\,dx\le cD^2/4$。 -/
private theorem s6b2_integral_aX_le_lin {D c θ : ℝ} (hD : 0 ≤ D) (h : ∀ x ∈ Icc 0 D, aX x θ ≤ c * x / 2) :
    ∫ x in (0 : ℝ)..D, aX x θ ≤ c * D ^ 2 / 4 := by
  have hint : IntervalIntegrable (fun x : ℝ => c / 2 * x) MeasureTheory.volume 0 D :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 D
  have hm := intervalIntegral.integral_mono_on hD (s6b2_intervalIntegrable_aX θ 0 D) hint
    (fun x hx => (h x hx).trans_eq (show c * x / 2 = c / 2 * x by ring))
  rw [intervalIntegral.integral_const_mul, integral_id] at hm
  linarith

/-- 本模块内部：$\int_0^DA_x(\theta)\,dx\le\pi D/2$（$A_x\le\pi/2$）。 -/
private theorem s6b2_integral_aX_le_pi {D θ : ℝ} (hD : 0 ≤ D) :
    ∫ x in (0 : ℝ)..D, aX x θ ≤ π / 2 * D := by
  have hm := intervalIntegral.integral_mono_on hD (s6b2_intervalIntegrable_aX θ 0 D)
    (intervalIntegrable_const (c := π / 2)) (fun x _ => (Real.arctan_lt_pi_div_two _).le)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
  linarith

/-- 本模块内部：$\int_0^D[3A_x(s)+4A_x(t)]\,dx=3\int_0^DA_x(s)\,dx+4\int_0^DA_x(t)\,dx$。 -/
private theorem s6b2_integral_three_four (D s t : ℝ) :
    ∫ x in (0 : ℝ)..D, (3 * aX x s + 4 * aX x t) =
      3 * (∫ x in (0 : ℝ)..D, aX x s) + 4 * ∫ x in (0 : ℝ)..D, aX x t := by
  rw [intervalIntegral.integral_add ((s6b2_intervalIntegrable_aX s _ _).const_mul 3)
    ((s6b2_intervalIntegrable_aX t _ _).const_mul 4), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- 第 502 行：$s,t\ge\pi/12$ 且至少一角不小于 $\pi/4$ 时，积分项除以 $D$ 至多 $[4(2+\sqrt3)+3]D/4$（$D>0$）。
约定值：前提允许 $s=\pi$ 或 $t=\pi$，那里 Lean 的 $\cot\pi=0$，`aX x π` 取 $0$（数学上的极限是 $-\pi/2$），不等式照样成立；主链只在 $s,t<\pi$ 处调用本陈述，端点由连续性覆盖（第 500 行）。 -/
theorem integral_aX_div_le {ρ s t : ℝ} (hρ : ρ ∈ Ico (3 / 4 : ℝ) 1) (hs : s ∈ Icc (π / 12) π)
    (ht : t ∈ Icc (π / 12) π) (hmax : π / 4 ≤ s ∨ π / 4 ≤ t) :
    (∫ x in (0 : ℝ)..(-Real.log ρ), (3 * aX x s + 4 * aX x t)) / -Real.log ρ ≤
      (4 * (2 + Real.sqrt 3) + 3) * -Real.log ρ / 4 := by
  obtain ⟨h0, h1⟩ := hρ
  have hD : 0 < -Real.log ρ := neg_pos.2 (Real.log_neg (by linarith) h1)
  set D := -Real.log ρ with hDdef
  have h3 := Real.sqrt_nonneg 3
  have hpt : ∀ x ∈ Icc (0 : ℝ) D,
      3 * aX x s + 4 * aX x t ≤ (4 * (2 + Real.sqrt 3) + 3) * x / 2 := by
    intro x hx
    rcases hmax with hs4 | ht4
    · have a1 := s6b2_aX_le_quarter hx.1 ⟨hs4, hs.2⟩
      have a2 := s6b2_aX_le_twelfth hx.1 ht
      linarith
    · have a1 := s6b2_aX_le_twelfth hx.1 hs
      have a2 := s6b2_aX_le_quarter hx.1 ⟨ht4, ht.2⟩
      nlinarith [mul_nonneg h3 hx.1, hx.1]
  have hm := intervalIntegral.integral_mono_on hD.le
    (((s6b2_intervalIntegrable_aX s 0 D).const_mul 3).add ((s6b2_intervalIntegrable_aX t 0 D).const_mul 4))
    (show IntervalIntegrable (fun x : ℝ => (4 * (2 + Real.sqrt 3) + 3) / 2 * x) MeasureTheory.volume 0 D from
      (continuous_const.mul continuous_id).intervalIntegrable 0 D)
    (fun x hx => (hpt x hx).trans_eq
      (show (4 * (2 + Real.sqrt 3) + 3) * x / 2 = (4 * (2 + Real.sqrt 3) + 3) / 2 * x by ring))
  rw [intervalIntegral.integral_const_mul, integral_id] at hm
  rw [div_le_iff₀ hD]
  nlinarith

/-- 第 502 行：$D<29/100$ 时 $[4(2+\sqrt3)+3]D/4<\pi/2$（$D=29/100$ 时约 $1.2998$）。 -/
theorem case_mid_const_lt {D : ℝ} (hD0 : 0 ≤ D) (hD : D < 29 / 100) : (4 * (2 + Real.sqrt 3) + 3) * D / 4 < π / 2 := by
  have h3 : Real.sqrt 3 < 1733 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hk : 4 * (2 + Real.sqrt 3) + 3 < 18 := by linarith
  have hp := Real.pi_gt_three
  nlinarith [mul_le_mul_of_nonneg_right hk.le hD0]

/-- 本模块内部：从 $(s,t)$ 沿线段走向 $(a,b)$，若 $\varepsilon\in(0,1)$ 处 $F\le B$ 且 $F$ 连续，则 $F(s,t)\le B$
（第 500 行「端点由连续性覆盖」）。 -/
private theorem s6b2_le_of_segment {F : ℝ × ℝ → ℝ} (hF : Continuous F) {s t a b B : ℝ}
    (h : ∀ ε ∈ Ioo (0 : ℝ) 1, F ((1 - ε) * s + ε * a, (1 - ε) * t + ε * b) ≤ B) : F (s, t) ≤ B := by
  have hg : Continuous (fun ε : ℝ => F ((1 - ε) * s + ε * a, (1 - ε) * t + ε * b)) :=
    hF.comp (by fun_prop)
  have hlim := (hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), F ((1 - ε) * s + ε * a, (1 - ε) * t + ε * b) ≤ B := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    exact h ε hε
  have := le_of_tendsto hlim hev
  simpa using this

/-- 本模块内部：$G_\rho-G$ 连续。 -/
private theorem s6b2_continuous_gRho_sub {ρ : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) :
    Continuous (fun p : ℝ × ℝ => gRho ρ p.1 p.2 - GFn p.1 p.2) :=
  (continuous_gRho_pair hρ).sub s5b_continuous_GFn_pair

/-- 本模块内部：第 502 行的区域内（含端点）$G_\rho-G\le-\pi D/4+[4(2+\sqrt3)+3]D^2/8$，$D>0$。开区间内由积分式与
`integral_aX_div_le` 得到，端点沿线段走向 $(\pi/2,\pi/2)$ 由连续性覆盖。 -/
private theorem s6b2_case_mid_bound {ρ s t : ℝ} (hρ : ρ ∈ Ico (3 / 4 : ℝ) 1) (hs : s ∈ Icc (π / 12) π)
    (ht : t ∈ Icc (π / 12) π) (hmax : π / 4 ≤ s ∨ π / 4 ≤ t) :
    gRho ρ s t - GFn s t ≤
      -(π * -Real.log ρ) / 4 + (4 * (2 + Real.sqrt 3) + 3) * (-Real.log ρ) ^ 2 / 8 := by
  obtain ⟨h0, h1⟩ := hρ
  have hρI : ρ ∈ Icc (3 / 4 : ℝ) 1 := ⟨h0, h1.le⟩
  have hD : 0 < -Real.log ρ := neg_pos.2 (Real.log_neg (by linarith) h1)
  have hp := Real.pi_pos
  refine s6b2_le_of_segment (F := fun p : ℝ × ℝ => gRho ρ p.1 p.2 - GFn p.1 p.2)
    (s6b2_continuous_gRho_sub hρI) (a := π / 2) (b := π / 2) fun ε hε => ?_
  obtain ⟨he0, he1⟩ := hε
  set s' := (1 - ε) * s + ε * (π / 2) with hs'
  set t' := (1 - ε) * t + ε * (π / 2) with ht'
  have hs1 : π / 12 ≤ s' := by nlinarith [hs.1]
  have hs2 : s' < π := by nlinarith [hs.2]
  have ht1 : π / 12 ≤ t' := by nlinarith [ht.1]
  have ht2 : t' < π := by nlinarith [ht.2]
  have hmax' : π / 4 ≤ s' ∨ π / 4 ≤ t' := by
    rcases hmax with h | h
    · left; nlinarith
    · right; nlinarith
  have hform := gRho_sub_GFn hρI ⟨by linarith, hs2⟩ ⟨by linarith, ht2⟩
  have hdiv := integral_aX_div_le ⟨h0, h1⟩ ⟨hs1, hs2.le⟩ ⟨ht1, ht2.le⟩ hmax'
  rw [div_le_iff₀ hD] at hdiv
  show gRho ρ s' t' - GFn s' t' ≤ _
  rw [hform]
  nlinarith

/-- 第 502 行「故 $G_\rho\le G$」。 -/
theorem gRho_le_GFn_case_mid {ρ s t : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) (hs : s ∈ Icc (π / 12) π)
    (ht : t ∈ Icc (π / 12) π) (hmax : π / 4 ≤ s ∨ π / 4 ≤ t) : gRho ρ s t ≤ GFn s t := by
  have hDm := neg_log_mem hρ
  have h29 := log_four_thirds_lt_29
  rcases hρ.2.lt_or_eq with h1 | h1
  · have hb := s6b2_case_mid_bound ⟨hρ.1, h1⟩ hs ht hmax
    have hc := case_mid_const_lt hDm.1 (by linarith [hDm.2])
    nlinarith [mul_le_mul_of_nonneg_left hc.le hDm.1]
  · rw [h1, gRho_one]

/-- 第 502 行「且 $D>0$ 时严格小于 $G$」。端点上的严格号要用一致的负上界 $-\pi D/4+[4(2+\sqrt3)+3]D^2/8<0$ 取极限，
单靠连续性只得非严格号。 -/
theorem gRho_lt_GFn_case_mid {ρ s t : ℝ} (hρ : ρ ∈ Ico (3 / 4 : ℝ) 1) (hs : s ∈ Icc (π / 12) π)
    (ht : t ∈ Icc (π / 12) π) (hmax : π / 4 ≤ s ∨ π / 4 ≤ t) : gRho ρ s t < GFn s t := by
  obtain ⟨h0, h1⟩ := hρ
  have hDm := neg_log_mem ⟨h0, h1.le⟩
  have h29 := log_four_thirds_lt_29
  have hD : 0 < -Real.log ρ := neg_pos.2 (Real.log_neg (by linarith) h1)
  have hb := s6b2_case_mid_bound ⟨h0, h1⟩ hs ht hmax
  have hc := case_mid_const_lt hDm.1 (by linarith [hDm.2])
  nlinarith [mul_lt_mul_of_pos_left hc hD]

/-- 第 503 行：$s\le\pi/12$、$t\ge\pi/4$ 时 $G_\rho\le G+\pi D/2+D^2/2$（$A_x(s)\le\pi/2$、$A_x(t)\le x/2$）。 -/
theorem gRho_le_case_s_small {ρ s t : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) (hs : s ∈ Icc 0 (π / 12))
    (ht : t ∈ Icc (π / 4) π) :
    gRho ρ s t ≤ GFn s t + π * -Real.log ρ / 2 + (-Real.log ρ) ^ 2 / 2 := by
  obtain ⟨h0, h1⟩ := hρ
  have hDm := neg_log_mem ⟨h0, h1⟩
  have hp := Real.pi_pos
  have hle := s6b2_le_of_segment (F := fun p : ℝ × ℝ => gRho ρ p.1 p.2 - GFn p.1 p.2)
    (s6b2_continuous_gRho_sub ⟨h0, h1⟩) (s := s) (t := t) (a := π / 24) (b := π / 2)
    (B := π * -Real.log ρ / 2 + (-Real.log ρ) ^ 2 / 2) fun ε hε => by
      obtain ⟨he0, he1⟩ := hε
      set s' := (1 - ε) * s + ε * (π / 24) with hs'
      set t' := (1 - ε) * t + ε * (π / 2) with ht'
      have hs1 : 0 < s' := by nlinarith [hs.1]
      have hs2 : s' < π := by nlinarith [hs.2]
      have ht1 : π / 4 ≤ t' := by nlinarith [ht.1]
      have ht2 : t' < π := by nlinarith [ht.2]
      have hform := gRho_sub_GFn ⟨h0, h1⟩ ⟨hs1, hs2⟩ ⟨by linarith, ht2⟩
      have hIs := s6b2_integral_aX_le_pi (θ := s') hDm.1
      have hIt := s6b2_integral_aX_le_lin (θ := t') hDm.1 fun x hx =>
        s6b2_aX_le_quarter hx.1 ⟨ht1, ht2.le⟩
      rw [s6b2_integral_three_four] at hform
      show gRho ρ s' t' - GFn s' t' ≤ _
      rw [hform]
      linarith
  simp only at hle
  linarith

/-- 第 503 行：$18/5+(22/7)(29/100)/2+(29/100)^2/2<4.11$（约 $4.09776$）。 -/
theorem case_s_small_num : (18 / 5 : ℝ) + 22 / 7 * (29 / 100) / 2 + (29 / 100) ^ 2 / 2 < 411 / 100 := by
  norm_num

/-- 第 503 行的结论：$G_\rho<4.11$（用命题 5.1(2)）。 -/
theorem gRho_lt_case_s_small {ρ s t : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) (hs : s ∈ Icc 0 (π / 12))
    (ht : t ∈ Icc (π / 4) π) : gRho ρ s t < 411 / 100 := by
  have h1 := gRho_le_case_s_small hρ hs ht
  have hp := Real.pi_pos
  have hpl := Real.pi_lt_d4
  have hmin : min s t ≤ tauConst := (min_le_left _ _).trans (by unfold tauConst; exact hs.2)
  have hG := prop51_two ⟨hs.1, by linarith [hs.2]⟩ ⟨by linarith [ht.1], ht.2⟩ hmin
  have hDm := neg_log_mem hρ
  have h29 := log_four_thirds_lt_29
  have hD29 : -Real.log ρ < 29 / 100 := by linarith [hDm.2]
  have hpD : π * -Real.log ρ ≤ 22 / 7 * (29 / 100) :=
    mul_le_mul (by linarith [Real.pi_lt_d4]) hD29.le hDm.1 (by norm_num)
  have hD2 : (-Real.log ρ) ^ 2 ≤ (29 / 100) ^ 2 := pow_le_pow_left₀ hDm.1 hD29.le 2
  have hnum := case_s_small_num
  linarith

/-- 第 504 行：$3\Lambda(s)-6\Lambda(s+t)=-3\Lambda(s+t)+3[\Lambda(s)-\Lambda(s+t)]$。 -/
theorem three_lob_sub_six_lob (s t : ℝ) :
    3 * lobachevsky s - 6 * lobachevsky (s + t) =
      -3 * lobachevsky (s + t) + 3 * (lobachevsky s - lobachevsky (s + t)) := by
  ring

/-- 第 504 行「由 $\Lambda'\ge-\ell_2$」：$t\ge0$ 时 $\Lambda(s)-\Lambda(s+t)\le\ell_2t$。 -/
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

/-- 第 504 行「由 $\Lambda'\ge-\ell_2$」的中值不等式版：$s\in[\pi/4,\pi]$、$t\in[0,\pi/12]$ 时 $\Lambda(s)-\Lambda(s+t)\le\ell_2t$。
区间跨过 $\pi$ 时在 $\pi$ 处拆成两段：$\Lambda$ 在 $\pi$ 处连续、不可导。 -/
theorem lob_sub_lob_add_le_mvt {s t : ℝ} (hs : s ∈ Icc (π / 4) π) (ht : t ∈ Icc 0 (π / 12)) :
    lobachevsky s - lobachevsky (s + t) ≤ Real.log 2 * t := by
  -- 内部不含 $k\pi$ 的区间上，中值不等式给出 $\Lambda(a)-\Lambda(b)\le\ell_2(b-a)$
  have seg : ∀ a b : ℝ, a ≤ b → (∀ x ∈ Ioo a b, Real.sin x ≠ 0) →
      lobachevsky a - lobachevsky b ≤ Real.log 2 * (b - a) := by
    intro a b hab hsin
    have hdiff : DifferentiableOn ℝ lobachevsky (interior (Icc a b)) := by
      intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_lobachevsky (hsin x hx)).differentiableAt.differentiableWithinAt
    have hbound : ∀ x ∈ interior (Icc a b), -Real.log 2 ≤ deriv lobachevsky x := by
      intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_lobachevsky (hsin x hx)).deriv]
      have hpos : 0 < |2 * Real.sin x| := abs_pos.2 (mul_ne_zero two_ne_zero (hsin x hx))
      have hle : |2 * Real.sin x| ≤ 2 := by
        rw [abs_mul, abs_two]
        nlinarith [Real.abs_sin_le_one x]
      linarith [Real.log_le_log hpos hle]
    have h := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv continuous_lobachevsky.continuousOn
      hdiff hbound a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
    linarith
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  have hpi := Real.pi_pos
  -- 不含 $\pi$ 的区间：$\sin$ 在 $(0,\pi)$ 内为正
  have sin_ne_of_pos : ∀ x : ℝ, 0 < x → x < π → Real.sin x ≠ 0 := fun x h0 h1 =>
    (Real.sin_pos_of_pos_of_lt_pi h0 h1).ne'
  rcases le_total (s + t) π with h | h
  · have := seg s (s + t) (by linarith)
      (fun x hx => sin_ne_of_pos x (by linarith [hx.1]) (by linarith [hx.2]))
    linarith
  · -- 跨过 $\pi$：$[s,\pi]$ 与 $[\pi,s+t]$ 两段；后一段 $\sin x=-\sin(x-\pi)$，$x-\pi\in(0,\pi/12)$
    have h1 := seg s π hs2 (fun x hx => sin_ne_of_pos x (by linarith [hx.1]) (by linarith [hx.2]))
    have h2 := seg π (s + t) h (fun x hx => by
      have e : Real.sin x = -Real.sin (x - π) := by rw [Real.sin_sub_pi, neg_neg]
      rw [e, neg_ne_zero]
      exact sin_ne_of_pos (x - π) (by linarith [hx.1]) (by linarith [hx.2]))
    linarith

/-- 第 504 行：$t\le\pi/12$、$s\ge\pi/4$ 时 $G\le5U+(3\ell_2+4u)t$。 -/
theorem GFn_le_case_t_small {s t : ℝ} (hs : s ∈ Icc (π / 4) π) (ht : t ∈ Icc 0 (π / 12)) :
    GFn s t ≤ 5 * lobachevsky (π / 6) + (3 * Real.log 2 + 4 * uConst) * t := by
  have hl := lob_sub_lob_add_le_mvt hs ht
  have hU1 := abs_le.1 (abs_lobachevsky_le (s + t))
  have hU2 := abs_le.1 (abs_lobachevsky_le t)
  have hu : (0 : ℝ) < uConst := by unfold uConst; norm_num
  have hs3 : uConst * (3 * s - 3 * π) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.le (by linarith [hs.2])
  unfold GFn
  rw [show 3 * lobachevsky s + 2 * lobachevsky t - 6 * lobachevsky (s + t) =
    (3 * lobachevsky s - 6 * lobachevsky (s + t)) + 2 * lobachevsky t by ring, three_lob_sub_six_lob]
  nlinarith

/-- 第 504 行：上式 $<3.31$（$t=\pi/12$ 时约 $3.2985$，用 $U<51/100$、$\ell_2<694/1000$、$\pi<22/7$）。 -/
theorem GFn_lt_case_t_small {s t : ℝ} (hs : s ∈ Icc (π / 4) π) (ht : t ∈ Icc 0 (π / 12)) :
    GFn s t < 331 / 100 := by
  have h := GFn_le_case_t_small hs ht
  have hU := lobachevsky_pi_div_six_lt
  have hl2 := log_two_bounds_series.2
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpl := Real.pi_lt_d4
  have ht1 : t ≤ 22 / 7 / 12 := by linarith [ht.2]
  have hk : 3 * Real.log 2 + 4 * uConst ≤ 3 * (694 / 1000) + 4 * (97 / 500) := by
    unfold uConst; linarith
  have hk0 : 0 ≤ 3 * Real.log 2 + 4 * uConst := by unfold uConst; linarith
  have hprod : (3 * Real.log 2 + 4 * uConst) * t ≤ (3 * (694 / 1000) + 4 * (97 / 500)) * (22 / 7 / 12) :=
    mul_le_mul hk ht1 ht.1 (by norm_num)
  linarith

/-- 第 504 行：$G_\rho\le G+3\pi D/4+3D^2/8$（$A_x(s)\le x/2$、$A_x(t)\le\pi/2$）。 -/
theorem gRho_le_case_t_small {ρ s t : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) (hs : s ∈ Icc (π / 4) π)
    (ht : t ∈ Icc 0 (π / 12)) :
    gRho ρ s t ≤ GFn s t + 3 * π * -Real.log ρ / 4 + 3 * (-Real.log ρ) ^ 2 / 8 := by
  obtain ⟨h0, h1⟩ := hρ
  have hDm := neg_log_mem ⟨h0, h1⟩
  have hp := Real.pi_pos
  have hle := s6b2_le_of_segment (F := fun p : ℝ × ℝ => gRho ρ p.1 p.2 - GFn p.1 p.2)
    (s6b2_continuous_gRho_sub ⟨h0, h1⟩) (s := s) (t := t) (a := π / 2) (b := π / 24)
    (B := 3 * π * -Real.log ρ / 4 + 3 * (-Real.log ρ) ^ 2 / 8) fun ε hε => by
      obtain ⟨he0, he1⟩ := hε
      set s' := (1 - ε) * s + ε * (π / 2) with hs'
      set t' := (1 - ε) * t + ε * (π / 24) with ht'
      have hs1 : π / 4 ≤ s' := by nlinarith [hs.1]
      have hs2 : s' < π := by nlinarith [hs.2]
      have ht1 : 0 < t' := by nlinarith [ht.1]
      have ht2 : t' < π := by nlinarith [ht.2]
      have hform := gRho_sub_GFn ⟨h0, h1⟩ ⟨by linarith, hs2⟩ ⟨ht1, ht2⟩
      have hIs := s6b2_integral_aX_le_lin (θ := s') hDm.1 fun x hx =>
        s6b2_aX_le_quarter hx.1 ⟨hs1, hs2.le⟩
      have hIt := s6b2_integral_aX_le_pi (θ := t') hDm.1
      rw [s6b2_integral_three_four] at hform
      show gRho ρ s' t' - GFn s' t' ≤ _
      rw [hform]
      linarith
  simp only at hle
  linarith

/-- 第 504 行：$3.31+3(22/7)(29/100)/4+3(29/100)^2/8<4.03$（约 $4.02511$）。 -/
theorem case_t_small_num : (331 / 100 : ℝ) + 3 * (22 / 7) * (29 / 100) / 4 + 3 * (29 / 100) ^ 2 / 8 < 403 / 100 := by
  norm_num

/-- 第 504 行的结论：$G_\rho<4.03$。 -/
theorem gRho_lt_case_t_small {ρ s t : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) (hs : s ∈ Icc (π / 4) π)
    (ht : t ∈ Icc 0 (π / 12)) : gRho ρ s t < 403 / 100 := by
  have h1 := gRho_le_case_t_small hρ hs ht
  have hG := GFn_lt_case_t_small hs ht
  have hDm := neg_log_mem hρ
  have h29 := log_four_thirds_lt_29
  have hD29 : -Real.log ρ < 29 / 100 := by linarith [hDm.2]
  have hpD : π * -Real.log ρ ≤ 22 / 7 * (29 / 100) :=
    mul_le_mul (by linarith [Real.pi_lt_d4]) hD29.le hDm.1 (by norm_num)
  have hD2 : (-Real.log ρ) ^ 2 ≤ (29 / 100) ^ 2 := pow_le_pow_left₀ hDm.1 hD29.le 2
  have hnum := case_t_small_num
  linarith

/-! ### 第 506 行：结论

原文：「于是当 $D>0$ 时恒有 $G_\rho<C_*$；当 $D=0$ 时 $G_1=G\le C_*$。若 $E_1=C_*$，则十二项均须取到 $G$ 的唯一全局极大点
$(s_*,t_*)$（第 5 节），即三行角全为 $s_*<0.831$、四列角全为 $t_*<1.729$，此时总角 $3s_*+4t_*<9.409<3\pi$，矛盾。因此对全体容许参数均有
$E_\rho<C_*$，由紧集上连续函数取最大值即得 $\sup E_\rho<C_*$。」 -/

/-- 第 506 行：$D>0$（$3/4\le\rho<1$）时 $[0,\pi]^2$ 上 $G_\rho<C_*$（四个区域合起来，用 $C_*>4.13$）。 -/
theorem gRho_lt_cStar {ρ s t : ℝ} (hρ : ρ ∈ Ico (3 / 4 : ℝ) 1) (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) :
    gRho ρ s t < cStar := by
  have hC := cStar_gt
  have hp := Real.pi_pos
  have hρI : ρ ∈ Icc (3 / 4 : ℝ) 1 := ⟨hρ.1, hρ.2.le⟩
  by_cases hlow : s ≤ π / 4 ∧ t ≤ π / 4
  · have h := gRho_le_case_low hρI ⟨hs.1, hlow.1⟩ ⟨ht.1, hlow.2⟩
    linarith [seven_U_lt]
  have hbig : π / 4 < s ∨ π / 4 < t := by
    rcases not_and_or.1 hlow with h | h
    · exact Or.inl (not_le.1 h)
    · exact Or.inr (not_le.1 h)
  by_cases hmid : π / 12 ≤ s ∧ π / 12 ≤ t
  · have h := gRho_lt_GFn_case_mid hρ ⟨hmid.1, hs.2⟩ ⟨hmid.2, ht.2⟩ (hbig.imp le_of_lt le_of_lt)
    exact h.trans_le (cStar_eq.2.2.2 s hs t ht)
  rcases not_and_or.1 hmid with hs12 | ht12
  · have hs12 := not_le.1 hs12
    have ht4 : π / 4 < t := hbig.resolve_left (by intro h; linarith)
    have h := gRho_lt_case_s_small hρI ⟨hs.1, hs12.le⟩ ⟨ht4.le, ht.2⟩
    linarith
  · have ht12 := not_le.1 ht12
    have hs4 : π / 4 < s := hbig.resolve_right (by intro h; linarith)
    have h := gRho_lt_case_t_small hρI ⟨hs4.le, hs.2⟩ ⟨ht.1, ht12.le⟩
    linarith

/-- 第 506 行：$D=0$ 时 $G_1=G\le C_*$。 -/
theorem gRho_one_le_cStar {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) : gRho 1 s t ≤ cStar := by
  rw [gRho_one]
  exact cStar_eq.2.2.2 s hs t ht

/-- 第 506 行：$3s_*+4t_*<9.409<3\pi$。 -/
theorem three_sStar_add_four_tStar_lt : 3 * sStar + 4 * tStar < 9409 / 1000 ∧ (9409 / 1000 : ℝ) < 3 * π := by
  obtain ⟨hs, ht⟩ := sStar_tStar_mem
  constructor
  · linarith [hs.2, ht.2]
  · linarith [Real.pi_gt_d2]

/-- 第 506 行：$\rho=1$ 时 $E_1<C_*$（等号要求三行角全为 $s_*$、四列角全为 $t_*$，与总角 $3\pi$ 矛盾）。 -/
theorem eRho_one_lt_cStar {x y : Fin 4 → ℝ} (hxy : AnglesIcc x y) (hx3 : x 3 = 0) (hS : totalAngle x y = 3 * π) :
    eRho 1 x y < cStar := by
  have e0 : Fin.castSucc (0 : Fin 3) = (0 : Fin 4) := rfl
  have e1 : Fin.castSucc (1 : Fin 3) = (1 : Fin 4) := rfl
  have e2 : Fin.castSucc (2 : Fin 3) = (2 : Fin 4) := rfl
  rw [eRho_eq_avg_gRho 1 hx3 hS]
  simp only [gRho_one]
  have hle : ∀ (i : Fin 3) (j : Fin 4), GFn (x i.castSucc) (y j) ≤ cStar := fun i j =>
    cStar_eq.2.2.2 _ (hxy.1 _) _ (hxy.2 _)
  -- 十二项全取到 $C_*$ 时，由唯一性三行角全为 $s_*$、四列角全为 $t_*$，与总角 $3\pi$ 矛盾
  have hex : ∃ (i : Fin 3) (j : Fin 4), GFn (x i.castSucc) (y j) < cStar := by
    by_contra hne
    push Not at hne
    have heq : ∀ (i : Fin 3) (j : Fin 4), x i.castSucc = sStar ∧ y j = tStar := fun i j =>
      eq_sStar_tStar_of_GFn_eq (hxy.1 _) (hxy.2 _) (le_antisymm (hle i j) (hne i j))
    have hx0 := (heq 0 0).1
    have hx1 := (heq 1 0).1
    have hx2 := (heq 2 0).1
    rw [e0] at hx0
    rw [e1] at hx1
    rw [e2] at hx2
    unfold totalAngle at hS
    simp only [Fin.sum_univ_four, hx0, hx1, hx2, hx3, (heq 0 0).2, (heq 0 1).2, (heq 0 2).2,
      (heq 0 3).2] at hS
    have h := three_sStar_add_four_tStar_lt
    linarith [h.1, h.2]
  obtain ⟨i0, j0, hlt⟩ := hex
  have h1 : ∀ i : Fin 3, ∑ j : Fin 4, GFn (x i.castSucc) (y j) ≤ ∑ _j : Fin 4, cStar := fun i =>
    Finset.sum_le_sum fun j _ => hle i j
  have h2 : ∑ j : Fin 4, GFn (x i0.castSucc) (y j) < ∑ _j : Fin 4, cStar :=
    Finset.sum_lt_sum (fun j _ => hle i0 j) ⟨j0, Finset.mem_univ _, hlt⟩
  have h3 : ∑ i : Fin 3, ∑ j : Fin 4, GFn (x i.castSucc) (y j) < ∑ _i : Fin 3, ∑ _j : Fin 4, cStar :=
    Finset.sum_lt_sum (fun i _ => h1 i) ⟨i0, Finset.mem_univ _, h2⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  push_cast at h3
  linarith

/-- 第 506 行：高径向段 $\rho\in[3/4,1]$ 上 $E_\rho<C_*$。 -/
theorem eRho_high_lt_cStar {ρ : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) {x y : Fin 4 → ℝ} (hxy : AnglesIcc x y)
    (hx3 : x 3 = 0) (hS : totalAngle x y = 3 * π) : eRho ρ x y < cStar := by
  rcases hρ.2.lt_or_eq with h1 | h1
  · rw [eRho_eq_avg_gRho ρ hx3 hS]
    have hlt : ∀ (i : Fin 3) (j : Fin 4), gRho ρ (x i.castSucc) (y j) < cStar := fun i j =>
      gRho_lt_cStar ⟨hρ.1, h1⟩ (hxy.1 _) (hxy.2 _)
    have h3 : ∑ i : Fin 3, ∑ j : Fin 4, gRho ρ (x i.castSucc) (y j) < ∑ _i : Fin 3, ∑ _j : Fin 4, cStar :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hlt i j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    push_cast at h3
    linarith
  · rw [h1]
    exact eRho_one_lt_cStar hxy hx3 hS

/-- 第 506 行「对全体容许参数均有 $E_\rho<C_*$」：第四行角为 $0$ 时，低径向段（`eRho_low_lt` 与 `cStar_gt`）与高径向段合起来。 -/
theorem eRho_lt_cStar_of_row_zero {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) {x y : Fin 4 → ℝ} (hxy : AnglesIcc x y)
    (hx3 : x 3 = 0) (hS : totalAngle x y = 3 * π) : eRho ρ x y < cStar := by
  rcases le_or_gt ρ (3 / 4) with h | h
  · exact (eRho_low_lt ⟨hρ.1, h⟩ hxy hx3 hS).trans cStar_gt
  · exact eRho_high_lt_cStar ⟨h.le, hρ.2⟩ hxy hx3 hS

/-- 本模块内部：第一组角中某个 $x_i=0$ 时，把 $x_i$ 换到第四行（`eRho_perm`）后用 `eRho_lt_cStar_of_row_zero`。 -/
private theorem s6b2_lt_cStar_of_row_eq_zero {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) {x y : Fin 4 → ℝ}
    (hxy : AnglesIcc x y) {i : Fin 4} (hi : x i = 0) (hS : totalAngle x y = 3 * π) : eRho ρ x y < cStar := by
  rw [← eRho_perm ρ x y (Equiv.swap i 3) (Equiv.refl _)]
  refine eRho_lt_cStar_of_row_zero hρ ⟨fun k => hxy.1 _, fun k => hxy.2 _⟩ ?_ ?_
  · simp [Equiv.swap_apply_right, hi]
  · unfold totalAngle at hS ⊢
    simp only [Function.comp_apply, Equiv.coe_refl, id]
    rw [Equiv.sum_comp (Equiv.swap i 3) x]
    exact hS

/-- 常规补全：任一角为 $0$ 时由置换与行列互换（`eRho_perm`、`eRho_swap`）归到第四行角为 $0$。 -/
theorem eRho_lt_cStar_of_zero_end {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) {x y : Fin 4 → ℝ} (hxy : AnglesIcc x y)
    (hzero : (∃ i, x i = 0) ∨ (∃ j, y j = 0)) (hS : totalAngle x y = 3 * π) : eRho ρ x y < cStar := by
  rcases hzero with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact s6b2_lt_cStar_of_row_eq_zero hρ hxy hi hS
  · rw [← eRho_swap ρ x y]
    refine s6b2_lt_cStar_of_row_eq_zero hρ ⟨hxy.2, hxy.1⟩ hj ?_
    unfold totalAngle at hS ⊢
    linarith

/-- 第 506 行与第 575 行所用的联合连续性：$(\rho,x,y)\mapsto E_\rho(x,y)$ 在 $[0,1]\times\mathbb R^4\times\mathbb R^4$ 上连续
（第 575 行「因 $\Lambda_\rho$ 的级数一致受控于 $1/(2n^2)$」）。 -/
theorem continuousOn_eRho :
    ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) => eRho p.1 p.2.1 p.2.2) (Icc 0 1 ×ˢ univ) := by
  have hL : ∀ g : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ, Continuous g →
      ContinuousOn (fun p => lobachevskyRho p.1 (g p)) (Icc 0 1 ×ˢ univ) := fun g hg =>
    s6b2_continuousOn_lobRho.comp (continuous_fst.prodMk hg).continuousOn
      (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hΛ : Continuous (fun p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      ∑ i, ∑ j, lobachevsky (p.2.1 i + p.2.2 j)) := by
    have := continuous_lobachevsky
    fun_prop
  unfold eRho
  exact ((continuousOn_finsetSum _ fun i _ => hL _ (by fun_prop)).add
    (continuousOn_finsetSum _ fun j _ => hL _ (by fun_prop))).sub
    (continuousOn_const.mul hΛ.continuousOn)

/-- 第 506 行「紧集」：$\rho\in[0,1]$、八角在 $[0,\pi]$ 内、总角 $3\pi$、至少一角为 $0$ 的参数集是紧集。 -/
theorem isCompact_zero_end_set :
    IsCompact {p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) | p.1 ∈ Icc 0 1 ∧ AnglesIcc p.2.1 p.2.2 ∧
      totalAngle p.2.1 p.2.2 = 3 * π ∧ ((∃ i, p.2.1 i = 0) ∨ (∃ j, p.2.2 j = 0))} := by
  have hK0 : IsCompact (Icc (0 : ℝ) 1 ×ˢ ((Set.pi univ fun _ : Fin 4 => Icc (0 : ℝ) π) ×ˢ
      (Set.pi univ fun _ : Fin 4 => Icc (0 : ℝ) π))) :=
    isCompact_Icc.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc))
  have c1 : IsClosed {p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) | p.1 ∈ Icc 0 1} :=
    isClosed_Icc.preimage continuous_fst
  have c2 : IsClosed {p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) | AnglesIcc p.2.1 p.2.2} := by
    unfold AnglesIcc
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)).inter
      (isClosed_iInter fun j => isClosed_Icc.preimage (by fun_prop))
  have c3 : IsClosed {p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) | totalAngle p.2.1 p.2.2 = 3 * π} :=
    isClosed_eq (by unfold totalAngle; fun_prop) continuous_const
  have c4 : IsClosed {p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) | (∃ i, p.2.1 i = 0) ∨ (∃ j, p.2.2 j = 0)} := by
    simp only [ofPred_or, ofPred_exists]
    exact (isClosed_iUnion_of_finite fun i => isClosed_eq (by fun_prop) continuous_const).union
      (isClosed_iUnion_of_finite fun j => isClosed_eq (by fun_prop) continuous_const)
  refine hK0.of_isClosed_subset (c1.inter (c2.inter (c3.inter c4))) ?_
  rintro p ⟨h1, h2, -, -⟩
  exact ⟨h1, fun i _ => h2.1 i, fun j _ => h2.2 j⟩

/-- **引理 6.1**（第 462 行）：在 $S=3\pi$ 且至少一角为 $0$ 的全体配置与 $0\le\rho\le1$ 上，$\sup E_\rho<C_*$。
写成「存在小于 $C_*$ 的一致上界」。 -/
theorem lemma_6_1 :
    ∃ c < cStar, ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ x y : Fin 4 → ℝ, AnglesIcc x y → totalAngle x y = 3 * π →
      ((∃ i, x i = 0) ∨ (∃ j, y j = 0)) → eRho ρ x y ≤ c := by
  obtain ⟨hw1, hw2, hw3⟩ := zero_end_witness
  have hne : {p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) | p.1 ∈ Icc 0 1 ∧ AnglesIcc p.2.1 p.2.2 ∧
      totalAngle p.2.1 p.2.2 = 3 * π ∧ ((∃ i, p.2.1 i = 0) ∨ (∃ j, p.2.2 j = 0))}.Nonempty :=
    ⟨(0, ![π, π, π, 0], ![0, 0, 0, 0]), ⟨⟨le_rfl, zero_le_one⟩, hw1, hw3, Or.inl ⟨3, hw2⟩⟩⟩
  obtain ⟨p, hpK, hmax⟩ := isCompact_zero_end_set.exists_isMaxOn hne
    (continuousOn_eRho.mono fun q hq => ⟨hq.1, mem_univ _⟩)
  refine ⟨eRho p.1 p.2.1 p.2.2, eRho_lt_cStar_of_zero_end hpK.1 hpK.2.1 hpK.2.2.2 hpK.2.2.1, ?_⟩
  intro ρ hρ x y hxy hS hz
  exact isMaxOn_iff.1 hmax (ρ, x, y) ⟨hρ, hxy, hS, hz⟩

end LinearVolumeBound
