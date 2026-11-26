module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# 有限区间 Abel–Plana 公式（原稿第 225 行用到）

原稿第 225 行：「对 $w\mapsto F_0(hw)$ 应用有限区间 Abel–Plana 公式并平移端点，得
$H(hk)-H(hP)=\sum_{j=P}^{k-1}F_0(hj)$」。原稿没有写出公式本身与它的前提，Mathlib 也没有这个公式。

## 原稿实际需要的版本

设 $g$ 在一个包含闭竖带 $\{x\le\operatorname{Re}w\le x+1\}$ 的开竖带上全纯，并在闭竖带上满足
$|g(w)|\le C(1+|\operatorname{Im}w|)$。则（一步版）
$$\int_x^{x+1}g(t)\,dt-\frac{g(x)+g(x+1)}2
  =i\int_0^\infty\frac{\bigl(g(x+1+iy)-g(x+1-iy)\bigr)-\bigl(g(x+iy)-g(x-iy)\bigr)}{e^{2\pi y}-1}\,dy.$$
等价地，记 $H_g(x)=\int_{w_0}^xg-\frac12g(x)-i\int_0^\infty\frac{g(x+iy)-g(x-iy)}{e^{2\pi y}-1}dy$，有
$H_g(x+1)-H_g(x)=g(x)$；逐步相加即原稿用的 $H(hk)-H(hP)=\sum_{j=P}^{k-1}F_0(hj)$。

教科书的增长条件是 $g(x+iy)=o(e^{2\pi|y|})$；原稿的 $F_0$ 只有线性增长，这里直接用线性增长陈述。

## 证法（原稿没给，本文件补的常规步骤）

记线性插值 $\ell(z)=g(x)+(g(x+1)-g(x))(z-x)$，$u=g-\ell$（在两个端点为零），
$E(z)=e^{-2\pi i(z-x)}-1$（零点是 $x+\mathbb Z$）。$u/E$ 在闭上半竖带上连续（两个角点是可去奇点）、内部全纯、
$\operatorname{Im}z\to+\infty$ 时趋于零，套 Mathlib 的半无限竖带 Cauchy 定理
`integral_boundary_unbounded_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on`。下半竖带用
$w\mapsto 2x+1-w$ 翻到上半竖带，得到同一种恒等式。两式相加时实轴上 $1/E(t)+1/E(2x+1-t)=-1$，竖边上合成
$(g(x\pm iy)$ 之差$)/(e^{2\pi y}-1)$，线性插值的贡献在两条竖边之间抵消。这条路线不需要留数定理，也不需要
$\delta\to0$ 的极限。

可去奇点用二阶差商 `dslope (dslope f x) (x+1)` 表示：$u/E$ 写成两个二阶差商之比，分子分母都在开竖带上全纯，
分母在闭竖带上不为零。
-/

@[expose] public section

namespace LinearVolumeBound

open Complex MeasureTheory intervalIntegral Set Filter Topology
open scoped Interval

/-! ### 陈述 -/

/-- Abel–Plana 核 $1/(e^{2\pi y}-1)$。 -/
noncomputable def apKernel (y : ℝ) : ℝ := 1 / (Real.exp (2 * Real.pi * y) - 1)

/-- $g$ 在一个包含闭竖带 $\{a\le\operatorname{Re}z\le b\}$ 的开竖带上全纯。 -/
def ApHolo (g : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∃ a' b' : ℝ, a' < a ∧ b < b' ∧ DifferentiableOn ℂ g {z : ℂ | z.re ∈ Ioo a' b'}

/-- 闭竖带 $\{a\le\operatorname{Re}z\le b\}$ 上的线性增长条件 $|g(z)|\le C(1+|\operatorname{Im}z|)$。 -/
def ApGrowth (g : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∃ C : ℝ, ∀ z : ℂ, z.re ∈ Icc a b → ‖g z‖ ≤ C * (1 + |z.im|)

/-- Abel–Plana 的原函数 $H_g(x)=\int_{w_0}^xg-\frac12g(x)-i\int_0^\infty(g(x+iy)-g(x-iy))/(e^{2\pi y}-1)\,dy$
（$x$ 取实数）。 -/
noncomputable def apPrim (g : ℂ → ℂ) (w₀ x : ℝ) : ℂ :=
  (∫ t in w₀..x, g t) - g x / 2 -
    I * ∫ y in Ioi (0 : ℝ), (g (x + y * I) - g (x - y * I)) * (apKernel y : ℂ)

/-! ### 二阶差商 -/

/-- 二阶差商 $D_2f(z)$：$f(x)=f(x+1)=0$ 时，$z\notin\{x,x+1\}$ 处等于 $f(z)/((z-x)(z-x-1))$。 -/
noncomputable def s5pD2 (f : ℂ → ℂ) (x : ℝ) : ℂ → ℂ := dslope (dslope f (x : ℂ)) ((x : ℂ) + 1)

theorem s5p_dslope_at_succ {f : ℂ → ℂ} {x : ℝ} (hx : f x = 0) (hx1 : f ((x : ℂ) + 1) = 0) :
    dslope f (x : ℂ) ((x : ℂ) + 1) = 0 := by
  rw [dslope_of_ne _ (by simp), slope_def_field, hx, hx1]
  simp

/-- $(z-x)(z-x-1)D_2f(z)=f(z)$ 对一切 $z$ 成立。 -/
theorem s5p_D2_mul {f : ℂ → ℂ} {x : ℝ} (hx : f x = 0) (hx1 : f ((x : ℂ) + 1) = 0) (z : ℂ) :
    (z - x) * (z - ((x : ℂ) + 1)) * s5pD2 f x z = f z := by
  have h1 := sub_smul_dslope (dslope f (x : ℂ)) ((x : ℂ) + 1) z
  have h2 := sub_smul_dslope f (x : ℂ) z
  rw [s5p_dslope_at_succ hx hx1, sub_zero, smul_eq_mul] at h1
  rw [hx, sub_zero, smul_eq_mul] at h2
  unfold s5pD2
  rw [mul_assoc, h1, h2]

theorem s5p_D2_eq {f : ℂ → ℂ} {x : ℝ} (hx : f x = 0) (hx1 : f ((x : ℂ) + 1) = 0) {z : ℂ}
    (h0 : z ≠ x) (h1 : z ≠ (x : ℂ) + 1) :
    s5pD2 f x z = f z / ((z - x) * (z - ((x : ℂ) + 1))) := by
  have hne : (z - x) * (z - ((x : ℂ) + 1)) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 h0) (sub_ne_zero.2 h1)
  rw [eq_div_iff hne, mul_comm, s5p_D2_mul hx hx1]

theorem s5p_D2_differentiableOn {f : ℂ → ℂ} {x : ℝ} {U : Set ℂ} (hU : IsOpen U) (hx : (x : ℂ) ∈ U)
    (hx1 : (x : ℂ) + 1 ∈ U) (hf : DifferentiableOn ℂ f U) : DifferentiableOn ℂ (s5pD2 f x) U :=
  (differentiableOn_dslope (hU.mem_nhds hx1)).2 ((differentiableOn_dslope (hU.mem_nhds hx)).2 hf)

/-- 二阶差商在端点的值由 $f$ 的导数决定：$D_2f(x)=-f'(x)$。 -/
theorem s5p_D2_at_left {f : ℂ → ℂ} {x : ℝ} (hx : f x = 0) (hx1 : f ((x : ℂ) + 1) = 0) {d : ℂ}
    (hf : HasDerivAt f d x) (hD : DifferentiableAt ℂ (s5pD2 f x) x) : s5pD2 f x x = -d := by
  have hp : HasDerivAt (fun z => (z - x) * (z - ((x : ℂ) + 1)) * s5pD2 f x z)
      ((1 * (x - ((x : ℂ) + 1)) + (x - x) * 1) * s5pD2 f x x +
        (x - x) * (x - ((x : ℂ) + 1)) * deriv (s5pD2 f x) x) (x : ℂ) :=
    (((hasDerivAt_id _).sub_const _).mul ((hasDerivAt_id _).sub_const _)).mul hD.hasDerivAt
  have he : (fun z => (z - x) * (z - ((x : ℂ) + 1)) * s5pD2 f x z) = f :=
    funext (s5p_D2_mul hx hx1)
  rw [he] at hp
  have := hp.unique hf
  linear_combination -this

/-- $D_2f(x+1)=f'(x+1)$。 -/
theorem s5p_D2_at_right {f : ℂ → ℂ} {x : ℝ} (hx : f x = 0) (hx1 : f ((x : ℂ) + 1) = 0) {d : ℂ}
    (hf : HasDerivAt f d ((x : ℂ) + 1)) (hD : DifferentiableAt ℂ (s5pD2 f x) ((x : ℂ) + 1)) :
    s5pD2 f x ((x : ℂ) + 1) = d := by
  have hp : HasDerivAt (fun z => (z - x) * (z - ((x : ℂ) + 1)) * s5pD2 f x z)
      ((1 * (((x : ℂ) + 1) - ((x : ℂ) + 1)) + (((x : ℂ) + 1) - x) * 1) * s5pD2 f x ((x : ℂ) + 1) +
        (((x : ℂ) + 1) - x) * (((x : ℂ) + 1) - ((x : ℂ) + 1)) * deriv (s5pD2 f x) ((x : ℂ) + 1))
      ((x : ℂ) + 1) :=
    (((hasDerivAt_id _).sub_const _).mul ((hasDerivAt_id _).sub_const _)).mul hD.hasDerivAt
  have he : (fun z => (z - x) * (z - ((x : ℂ) + 1)) * s5pD2 f x z) = f :=
    funext (s5p_D2_mul hx hx1)
  rw [he] at hp
  have := hp.unique hf
  linear_combination this

/-! ### 上半竖带上的被积函数 $u/E$ -/

/-- $E(z)=e^{-2\pi i(z-x)}-1$，零点是 $x+\mathbb Z$。 -/
noncomputable def s5pE (x : ℝ) (z : ℂ) : ℂ := cexp (-(2 * Real.pi * I) * (z - x)) - 1

/-- 线性插值 $\ell(z)=g(x)+(g(x+1)-g(x))(z-x)$ 的余项 $u=g-\ell$。 -/
noncomputable def s5pU (g : ℂ → ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  g z - (g x + (g ((x : ℂ) + 1) - g x) * (z - x))

/-- $u/E$，两个角点用二阶差商补上可去奇点。 -/
noncomputable def s5pFU (g : ℂ → ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  s5pD2 (s5pU g x) x z / s5pD2 (s5pE x) x z

theorem s5p_E_left (x : ℝ) : s5pE x x = 0 := by simp [s5pE]

theorem s5p_exp_neg_two_pi_I : cexp (-(2 * (Real.pi : ℂ) * I)) = 1 := by
  rw [show -(2 * (Real.pi : ℂ) * I) = ((-1 : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

theorem s5p_E_right (x : ℝ) : s5pE x ((x : ℂ) + 1) = 0 := by
  simp only [s5pE, add_sub_cancel_left, mul_one]
  rw [s5p_exp_neg_two_pi_I, sub_self]

theorem s5p_U_left (g : ℂ → ℂ) (x : ℝ) : s5pU g x x = 0 := by simp [s5pU]

theorem s5p_U_right (g : ℂ → ℂ) (x : ℝ) : s5pU g x ((x : ℂ) + 1) = 0 := by simp [s5pU]

theorem s5p_hasDerivAt_E (x : ℝ) (z : ℂ) :
    HasDerivAt (s5pE x) (cexp (-(2 * Real.pi * I) * (z - x)) * (-(2 * Real.pi * I))) z := by
  have h : HasDerivAt (fun z : ℂ => -(2 * Real.pi * I) * (z - x)) (-(2 * Real.pi * I) * 1) z :=
    ((hasDerivAt_id z).sub_const _).const_mul _
  rw [mul_one] at h
  exact h.cexp.sub_const 1

theorem s5p_E_ne_zero {x : ℝ} {z : ℂ} (hz : z.re ∈ Icc x (x + 1)) (h0 : z ≠ x)
    (h1 : z ≠ (x : ℂ) + 1) : s5pE x z ≠ 0 := by
  intro h
  rw [s5pE, sub_eq_zero, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
  have hz' : z = x - n := by
    have : (z - x) * (2 * Real.pi * I) = (-n) * (2 * Real.pi * I) := by linear_combination -hn
    have := mul_right_cancel₀ hpi this
    linear_combination this
  have hre : z.re = x - n := by rw [hz']; simp
  rw [hre] at hz
  have hn1 : (n : ℝ) ≤ 0 := by linarith [hz.1]
  have hn2 : (-1 : ℝ) ≤ n := by linarith [hz.2]
  have : n = 0 ∨ n = -1 := by
    have a : n ≤ 0 := by exact_mod_cast hn1
    have b : -1 ≤ n := by exact_mod_cast hn2
    omega
  rcases this with rfl | rfl
  · exact h0 (by simpa using hz')
  · exact h1 (by rw [hz']; push_cast; ring)

/-- 开竖带 $\{a'<\operatorname{Re}z<b'\}$ 是开集。 -/
theorem s5p_isOpen_strip (a' b' : ℝ) : IsOpen {z : ℂ | z.re ∈ Ioo a' b'} :=
  isOpen_Ioo.preimage Complex.continuous_re

theorem s5p_D2E_differentiableAt (x : ℝ) (z : ℂ) : DifferentiableAt ℂ (s5pD2 (s5pE x) x) z := by
  have hE : DifferentiableOn ℂ (s5pE x) univ := fun w _ =>
    (s5p_hasDerivAt_E x w).differentiableAt.differentiableWithinAt
  exact (s5p_D2_differentiableOn isOpen_univ (mem_univ _) (mem_univ _) hE).differentiableAt
    univ_mem

/-- 分母 $D_2E$ 在闭竖带上不为零。 -/
theorem s5p_D2E_ne_zero {x : ℝ} {z : ℂ} (hz : z.re ∈ Icc x (x + 1)) : s5pD2 (s5pE x) x z ≠ 0 := by
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
  by_cases h0 : z = x
  · subst h0
    rw [s5p_D2_at_left (s5p_E_left x) (s5p_E_right x) (s5p_hasDerivAt_E x x)
      (s5p_D2E_differentiableAt x x)]
    simp
  by_cases h1 : z = (x : ℂ) + 1
  · subst h1
    rw [s5p_D2_at_right (s5p_E_left x) (s5p_E_right x) (s5p_hasDerivAt_E x _)
      (s5p_D2E_differentiableAt x _)]
    simp only [add_sub_cancel_left, mul_one]
    rw [s5p_exp_neg_two_pi_I, one_mul]
    simp
  rw [s5p_D2_eq (s5p_E_left x) (s5p_E_right x) h0 h1]
  exact div_ne_zero (s5p_E_ne_zero hz h0 h1)
    (mul_ne_zero (sub_ne_zero.2 h0) (sub_ne_zero.2 h1))

theorem s5p_FU_eq {g : ℂ → ℂ} {x : ℝ} {z : ℂ} (h0 : z ≠ x) (h1 : z ≠ (x : ℂ) + 1) :
    s5pFU g x z = s5pU g x z / s5pE x z := by
  unfold s5pFU
  rw [s5p_D2_eq (s5p_U_left g x) (s5p_U_right g x) h0 h1,
    s5p_D2_eq (s5p_E_left x) (s5p_E_right x) h0 h1]
  have hne : (z - x) * (z - ((x : ℂ) + 1)) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 h0) (sub_ne_zero.2 h1)
  rw [div_div_div_cancel_right₀ hne]

/-- $u/E$ 在闭竖带的每一点全纯。 -/
theorem s5p_FU_differentiableAt {g : ℂ → ℂ} {x : ℝ} (hg : ApHolo g x (x + 1)) {z : ℂ}
    (hz : z.re ∈ Icc x (x + 1)) : DifferentiableAt ℂ (s5pFU g x) z := by
  obtain ⟨a', b', ha, hb, hd⟩ := hg
  have hU := s5p_isOpen_strip a' b'
  have hx : (x : ℂ) ∈ {z : ℂ | z.re ∈ Ioo a' b'} := by
    simp only [mem_ofPred_eq, ofReal_re, mem_Ioo]; constructor <;> linarith
  have hx1 : (x : ℂ) + 1 ∈ {z : ℂ | z.re ∈ Ioo a' b'} := by
    simp only [mem_ofPred_eq, add_re, ofReal_re, one_re, mem_Ioo]; constructor <;> linarith
  have hzU : z ∈ {z : ℂ | z.re ∈ Ioo a' b'} := by
    simp only [mem_ofPred_eq, mem_Ioo]; constructor <;> linarith [hz.1, hz.2]
  have hu : DifferentiableOn ℂ (s5pU g x) {z : ℂ | z.re ∈ Ioo a' b'} := by
    unfold s5pU
    exact hd.sub ((differentiableOn_const _).add
      ((differentiableOn_const _).mul (differentiableOn_id.sub (differentiableOn_const _))))
  have hD := (s5p_D2_differentiableOn hU hx hx1 hu).differentiableAt (hU.mem_nhds hzU)
  exact hD.div (s5p_D2E_differentiableAt x z) (s5p_D2E_ne_zero hz)

/-- 增长条件推出 $|u(z)|\le B(1+|\operatorname{Im}z|)$。 -/
theorem s5p_norm_U_le {g : ℂ → ℂ} {x : ℝ} (hgr : ApGrowth g x (x + 1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, z.re ∈ Icc x (x + 1) → ‖s5pU g x z‖ ≤ B * (1 + |z.im|) := by
  obtain ⟨C, hC⟩ := hgr
  refine ⟨|C| + ‖g x‖ + ‖g ((x : ℂ) + 1) - g x‖, by positivity, fun z hz => ?_⟩
  have hzx : ‖z - x‖ ≤ 1 + |z.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    have : |z.re - x| ≤ 1 := abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
    linarith
  have hg := hC z hz
  have hy : (0 : ℝ) ≤ 1 + |z.im| := by positivity
  have hCabs : C * (1 + |z.im|) ≤ |C| * (1 + |z.im|) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hy
  have hgx : ‖g x‖ ≤ ‖g x‖ * (1 + |z.im|) :=
    le_mul_of_one_le_right (norm_nonneg _) (by linarith [abs_nonneg z.im])
  calc ‖s5pU g x z‖ ≤ ‖g z‖ + (‖g x‖ + ‖g ((x : ℂ) + 1) - g x‖ * ‖z - x‖) := by
        unfold s5pU
        refine (norm_sub_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans ?_) _)
        rw [norm_mul]
    _ ≤ |C| * (1 + |z.im|) + (‖g x‖ * (1 + |z.im|) + ‖g ((x : ℂ) + 1) - g x‖ * (1 + |z.im|)) := by
        gcongr
        linarith
    _ = (|C| + ‖g x‖ + ‖g ((x : ℂ) + 1) - g x‖) * (1 + |z.im|) := by ring

/-- $\operatorname{Im}z\ge1$ 时 $|E(z)|\ge e^{2\pi\operatorname{Im}z}/2$。 -/
theorem s5p_norm_E_ge {x : ℝ} {z : ℂ} (hz : 1 ≤ z.im) :
    Real.exp (2 * Real.pi * z.im) / 2 ≤ ‖s5pE x z‖ := by
  have hre : (-(2 * (Real.pi : ℂ) * I) * (z - x)).re = 2 * Real.pi * z.im := by
    simp [mul_re, mul_im]
  have h1 : ‖cexp (-(2 * Real.pi * I) * (z - x))‖ - ‖(1 : ℂ)‖ ≤ ‖s5pE x z‖ := norm_sub_norm_le _ _
  rw [Complex.norm_exp, hre, norm_one] at h1
  have h2 : (2 : ℝ) ≤ Real.exp (2 * Real.pi * z.im) := by
    have : (1 : ℝ) ≤ 2 * Real.pi * z.im := by nlinarith [Real.pi_gt_three]
    have := Real.add_one_le_exp (2 * Real.pi * z.im)
    linarith
  linarith

/-- $\operatorname{Im}z\ge1$ 时 $|u/E|\le 2Be^{-\operatorname{Im}z}$。 -/
theorem s5p_norm_FU_le {g : ℂ → ℂ} {x : ℝ} (hgr : ApGrowth g x (x + 1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, z.re ∈ Icc x (x + 1) → 1 ≤ z.im →
      ‖s5pFU g x z‖ ≤ 2 * B * Real.exp (-z.im) := by
  obtain ⟨B, hB0, hB⟩ := s5p_norm_U_le hgr
  refine ⟨B, hB0, fun z hz hy => ?_⟩
  have h0 : z ≠ x := fun h => by rw [h] at hy; simp at hy; linarith
  have h1 : z ≠ (x : ℂ) + 1 := fun h => by rw [h] at hy; simp at hy; linarith
  rw [s5p_FU_eq h0 h1, norm_div]
  have hE := s5p_norm_E_ge (x := x) hy
  have hEpos : 0 < Real.exp (2 * Real.pi * z.im) / 2 := by positivity
  have hU := hB z hz
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ z.im)] at hU
  have hexp : 1 + z.im ≤ Real.exp z.im := by linarith [Real.add_one_le_exp z.im]
  rw [div_le_iff₀ (hEpos.trans_le hE)]
  have e : Real.exp (-z.im) * Real.exp (2 * Real.pi * z.im) =
      Real.exp z.im * Real.exp ((2 * Real.pi - 2) * z.im) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hge : 1 ≤ Real.exp ((2 * Real.pi - 2) * z.im) :=
    Real.one_le_exp (by nlinarith [Real.pi_gt_three])
  have key : B * Real.exp z.im ≤ 2 * B * Real.exp (-z.im) * (Real.exp (2 * Real.pi * z.im) / 2) := by
    have h3 : 2 * B * Real.exp (-z.im) * (Real.exp (2 * Real.pi * z.im) / 2) =
        B * (Real.exp z.im * Real.exp ((2 * Real.pi - 2) * z.im)) := by rw [← e]; ring
    rw [h3]
    have := mul_le_mul_of_nonneg_left hge (Real.exp_pos z.im).le
    nlinarith
  calc ‖s5pU g x z‖ ≤ B * (1 + z.im) := hU
    _ ≤ B * Real.exp z.im := mul_le_mul_of_nonneg_left hexp hB0
    _ ≤ 2 * B * Real.exp (-z.im) * (Real.exp (2 * Real.pi * z.im) / 2) := key
    _ ≤ 2 * B * Real.exp (-z.im) * ‖s5pE x z‖ := by gcongr
/-- $\operatorname{Im}z\to+\infty$ 时 $u/E\to0$，在闭竖带内一致。 -/
theorem s5p_FU_tendsto {g : ℂ → ℂ} {x : ℝ} (hgr : ApGrowth g x (x + 1)) :
    Tendsto (s5pFU g x) (comap im atTop ⊓ 𝓟 ([[x, x + 1]] ×ℂ univ)) (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := s5p_norm_FU_le hgr
  have hlim : Tendsto (fun z : ℂ => 2 * B * Real.exp (-z.im))
      (comap im atTop ⊓ 𝓟 ([[x, x + 1]] ×ℂ univ)) (𝓝 0) := by
    have : Tendsto (fun y : ℝ => 2 * B * Real.exp (-y)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * B))
    exact (this.comp tendsto_comap).mono_left inf_le_left
  refine squeeze_zero_norm' ?_ hlim
  have h1 : {z : ℂ | 1 ≤ z.im} ∈ comap im atTop := ⟨Ici 1, Ici_mem_atTop 1, fun z hz => hz⟩
  filter_upwards [mem_inf_of_left h1, mem_inf_of_right (mem_principal_self _)] with z hz1 hz2
  have hre : z.re ∈ Icc x (x + 1) := by
    have := (mem_reProdIm.1 hz2).1
    rwa [uIcc_of_le (by linarith)] at this
  exact hB z hre hz1

theorem s5p_FU_vertical_continuous {g : ℂ → ℂ} {x : ℝ} (hg : ApHolo g x (x + 1)) {c : ℝ}
    (hc : c ∈ Icc x (x + 1)) : Continuous (fun y : ℝ => s5pFU g x (c + y * I)) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hz : ((c : ℂ) + y * I).re ∈ Icc x (x + 1) := by simpa using hc
  have hf : Continuous (fun y : ℝ => (c : ℂ) + y * I) := by fun_prop
  exact ContinuousAt.comp (g := s5pFU g x) (f := fun y : ℝ => (c : ℂ) + y * I)
    (s5p_FU_differentiableAt hg hz).continuousAt hf.continuousAt

theorem s5p_FU_integrableOn {g : ℂ → ℂ} {x : ℝ} (hg : ApHolo g x (x + 1))
    (hgr : ApGrowth g x (x + 1)) {c : ℝ} (hc : c ∈ Icc x (x + 1)) :
    IntegrableOn (fun y : ℝ => s5pFU g x (c + y * I)) (Ioi 0) := by
  obtain ⟨B, hB0, hB⟩ := s5p_norm_FU_le hgr
  have hcont := s5p_FU_vertical_continuous hg hc
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 1 one_pos).const_mul (2 * B))
    hcont.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
  have := hB (c + y * I) (by simpa using hc) (by simpa using (le_of_lt hy))
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add] at this
  simpa using this

/-- 上半竖带的 Cauchy 定理套在 $u/E$ 上。 -/
theorem s5p_upper_identity {g : ℂ → ℂ} {x : ℝ} (hg : ApHolo g x (x + 1))
    (hgr : ApGrowth g x (x + 1)) :
    (∫ t in x..x + 1, s5pFU g x t) + I * (∫ y in Ioi (0 : ℝ), s5pFU g x ((x : ℂ) + 1 + y * I)) -
      I * (∫ y in Ioi (0 : ℝ), s5pFU g x (x + y * I)) = 0 := by
  have hle : x ≤ x + 1 := by linarith
  have hint1 := s5p_FU_integrableOn hg hgr (c := x) ⟨le_rfl, hle⟩
  have hint2 := s5p_FU_integrableOn hg hgr (c := x + 1) ⟨hle, le_rfl⟩
  have hcont : ContinuousOn (s5pFU g x) ([[x, x + 1]] ×ℂ Ici 0) := by
    intro z hz
    have hre : z.re ∈ Icc x (x + 1) := by
      have := (mem_reProdIm.1 hz).1
      rwa [uIcc_of_le hle] at this
    exact (s5p_FU_differentiableAt hg hre).continuousAt.continuousWithinAt
  have hdiff : ∀ z ∈ (Ioo (min x (x + 1)) (max x (x + 1)) ×ℂ Ioi 0) \ (∅ : Set ℂ),
      DifferentiableAt ℂ (s5pFU g x) z := by
    intro z hz
    have := (mem_reProdIm.1 hz.1).1
    rw [min_eq_left hle, max_eq_right hle] at this
    exact s5p_FU_differentiableAt hg ⟨this.1.le, this.2.le⟩
  have key :=
    Complex.integral_boundary_unbounded_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on
      (f := s5pFU g x) (x₁ := x) (x₂ := x + 1) 0 hcont ∅ countable_empty hdiff hint1 hint2
      (s5p_FU_tendsto hgr)
  simpa [smul_eq_mul] using key

/-! ### 下半竖带：翻到上半竖带 -/

/-- 关于竖带中线的反射 $\tilde g(w)=g(2x+1-w)$。 -/
noncomputable def s5pRefl (g : ℂ → ℂ) (x : ℝ) (w : ℂ) : ℂ := g (2 * (x : ℂ) + 1 - w)

theorem s5p_refl_holo {g : ℂ → ℂ} {x : ℝ} (hg : ApHolo g x (x + 1)) :
    ApHolo (s5pRefl g x) x (x + 1) := by
  obtain ⟨a', b', ha, hb, hd⟩ := hg
  refine ⟨2 * x + 1 - b', 2 * x + 1 - a', by linarith, by linarith, ?_⟩
  refine hd.comp ((differentiableOn_const _).sub differentiableOn_id) fun w hw => ?_
  simp only [mem_ofPred_eq, mem_Ioo, sub_re, add_re, mul_re, ofReal_re, ofReal_im, one_re] at hw ⊢
  norm_num at hw ⊢
  constructor <;> linarith [hw.1, hw.2]

theorem s5p_refl_growth {g : ℂ → ℂ} {x : ℝ} (hgr : ApGrowth g x (x + 1)) :
    ApGrowth (s5pRefl g x) x (x + 1) := by
  obtain ⟨C, hC⟩ := hgr
  refine ⟨C, fun w hw => ?_⟩
  have hre : (2 * (x : ℂ) + 1 - w).re ∈ Icc x (x + 1) := by
    simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, one_re]
    norm_num
    constructor <;> linarith [hw.1, hw.2]
  have := hC _ hre
  simpa [s5pRefl, abs_neg] using this

theorem s5p_U_refl (g : ℂ → ℂ) (x : ℝ) (w : ℂ) :
    s5pU (s5pRefl g x) x w = s5pU g x (2 * (x : ℂ) + 1 - w) := by
  simp only [s5pU, s5pRefl]
  rw [show 2 * (x : ℂ) + 1 - x = x + 1 by ring, show 2 * (x : ℂ) + 1 - (x + 1) = x by ring]
  ring

/-! ### 竖边与实轴上的取值 -/

theorem s5p_E_vert (x y : ℝ) (c : ℂ) (hc : c = x ∨ c = (x : ℂ) + 1) :
    s5pE x (c + y * I) = (Real.exp (2 * Real.pi * y) - 1 : ℝ) := by
  rcases hc with rfl | rfl
  · rw [s5pE, show -(2 * (Real.pi : ℂ) * I) * ((x : ℂ) + y * I - x) = ((2 * Real.pi * y : ℝ) : ℂ) by
      push_cast; ring_nf; rw [I_sq]; ring]
    rw [← Complex.ofReal_exp]
    push_cast
    ring
  · rw [s5pE, show -(2 * (Real.pi : ℂ) * I) * ((x : ℂ) + 1 + y * I - x) =
        -(2 * (Real.pi : ℂ) * I) + ((2 * Real.pi * y : ℝ) : ℂ) by push_cast; ring_nf; rw [I_sq]; ring,
      Complex.exp_add, s5p_exp_neg_two_pi_I, one_mul, ← Complex.ofReal_exp]
    push_cast
    ring

/-- 竖边上 $u/E=u\cdot k(y)$，$k(y)=1/(e^{2\pi y}-1)$。 -/
theorem s5p_FU_vert {g : ℂ → ℂ} {x y : ℝ} (hy : 0 < y) (c : ℂ) (hc : c = x ∨ c = (x : ℂ) + 1) :
    s5pFU g x (c + y * I) = s5pU g x (c + y * I) * (apKernel y : ℂ) := by
  have him : (c + y * I).im = y := by rcases hc with rfl | rfl <;> simp
  have h0 : c + y * I ≠ x := fun h => by rw [h] at him; simp at him; linarith
  have h1 : c + y * I ≠ (x : ℂ) + 1 := fun h => by rw [h] at him; simp at him; linarith
  rw [s5p_FU_eq h0 h1, s5p_E_vert x y c hc, apKernel]
  push_cast
  ring

/-- 实轴上 $1/E(t)+1/E(2x+1-t)=-1$，所以两半竖带的实轴积分合成 $-\int u$。 -/
theorem s5p_FU_real_sum {g : ℂ → ℂ} {x s : ℝ} (hs : s ∈ Ioo x (x + 1)) :
    s5pFU g x s + s5pFU (s5pRefl g x) x ((2 * x + 1 - s : ℝ) : ℂ) = -s5pU g x s := by
  have hs0 : (s : ℂ) ≠ x := fun h => by have := congrArg re h; simp at this; linarith [hs.1]
  have hs1 : (s : ℂ) ≠ (x : ℂ) + 1 := fun h => by
    have := congrArg re h; simp at this; linarith [hs.2]
  have ht0 : ((2 * x + 1 - s : ℝ) : ℂ) ≠ x := fun h => by
    have := congrArg re h; simp at this; linarith [hs.2]
  have ht1 : ((2 * x + 1 - s : ℝ) : ℂ) ≠ (x : ℂ) + 1 := fun h => by
    have := congrArg re h; simp at this; linarith [hs.1]
  have hsre : (s : ℂ).re ∈ Icc x (x + 1) := by simp; exact ⟨hs.1.le, hs.2.le⟩
  have htre : ((2 * x + 1 - s : ℝ) : ℂ).re ∈ Icc x (x + 1) := by
    simp only [ofReal_re]; constructor <;> linarith [hs.1, hs.2]
  have hE1 := s5p_E_ne_zero hsre hs0 hs1
  have hE2 := s5p_E_ne_zero htre ht0 ht1
  rw [s5p_FU_eq hs0 hs1, s5p_FU_eq ht0 ht1, s5p_U_refl]
  rw [show 2 * (x : ℂ) + 1 - ((2 * x + 1 - s : ℝ) : ℂ) = s by push_cast; ring]
  set w := cexp (-(2 * (Real.pi : ℂ) * I) * ((s : ℂ) - x)) with hw
  have hE1' : s5pE x s = w - 1 := rfl
  have hE2' : s5pE x ((2 * x + 1 - s : ℝ) : ℂ) = w⁻¹ - 1 := by
    rw [s5pE, hw, ← Complex.exp_neg,
      show -(2 * (Real.pi : ℂ) * I) * (((2 * x + 1 - s : ℝ) : ℂ) - x) =
        -(2 * (Real.pi : ℂ) * I) + -(-(2 * (Real.pi : ℂ) * I) * ((s : ℂ) - x)) by push_cast; ring,
      Complex.exp_add, s5p_exp_neg_two_pi_I, one_mul]
  rw [hE1'] at hE1 ⊢
  rw [hE2'] at hE2 ⊢
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hw1 : w - 1 ≠ 0 := hE1
  have hw2 : 1 - w ≠ 0 := fun h => hw1 (by linear_combination -h)
  have hinv : w⁻¹ - 1 = (1 - w) / w := by field_simp
  rw [hinv]
  field_simp
  ring


/-! ### 合成 -/

theorem s5p_continuousAt_real {g : ℂ → ℂ} {a b : ℝ} (hg : ApHolo g a b) {t : ℝ} (ht : t ∈ Icc a b) :
    ContinuousAt g t := by
  obtain ⟨a', b', ha, hb, hd⟩ := hg
  have hm : (t : ℂ) ∈ {z : ℂ | z.re ∈ Ioo a' b'} := by
    simp only [mem_ofPred_eq, ofReal_re, mem_Ioo]; constructor <;> linarith [ht.1, ht.2]
  exact (hd.differentiableAt ((s5p_isOpen_strip a' b').mem_nhds hm)).continuousAt

theorem s5p_intervalIntegrable {g : ℂ → ℂ} {a b : ℝ} (hg : ApHolo g a b) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => g t) volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht => ?_
  rw [uIcc_of_le hab] at ht
  exact ((s5p_continuousAt_real hg ht).comp continuous_ofReal.continuousAt).continuousWithinAt

/-- $\int_x^{x+1}\ell=\frac{g(x)+g(x+1)}2$。 -/
theorem s5p_integral_lin (g : ℂ → ℂ) (x : ℝ) :
    (∫ t in x..x + 1, (g x + (g ((x : ℂ) + 1) - g x) * ((t : ℂ) - x))) =
      (g x + g ((x : ℂ) + 1)) / 2 := by
  have h1 : (∫ t in x..x + 1, ((t : ℂ) - x)) = 1 / 2 := by
    have e : (fun t : ℝ => (t : ℂ) - x) = fun t : ℝ => ((t - x : ℝ) : ℂ) := by
      ext t; push_cast; ring
    rw [e, intervalIntegral.integral_comp_sub_right (fun t : ℝ => (t : ℂ)) x,
      intervalIntegral.integral_ofReal, integral_id]
    simp only [sub_self, add_sub_cancel_left]
    norm_num
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((Continuous.intervalIntegrable (by fun_prop) _ _)),
    intervalIntegral.integral_const_mul, h1, intervalIntegral.integral_const]
  simp only [add_sub_cancel_left, one_smul]
  ring

/-- $\int_0^\infty y/(e^{2\pi y}-1)\,dy<\infty$。 -/
theorem s5p_integrableOn_mul_kernel :
    IntegrableOn (fun y : ℝ => ((y * apKernel y : ℝ) : ℂ)) (Ioi 0) := by
  have hb : ∀ y ∈ Ioi (0 : ℝ), ‖((y * apKernel y : ℝ) : ℂ)‖ ≤ Real.exp (-1 * y) := by
    intro y hy
    have hy0 : 0 < y := hy
    have hd : 0 < Real.exp (2 * Real.pi * y) - 1 := by
      have : 0 < 2 * Real.pi * y := by positivity
      linarith [Real.add_one_le_exp (2 * Real.pi * y)]
    have hk : 0 ≤ y * apKernel y := by unfold apKernel; positivity
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk, apKernel, mul_one_div,
      div_le_iff₀ hd]
    have e : Real.exp (-1 * y) * (Real.exp (2 * Real.pi * y) - 1) =
        Real.exp ((2 * Real.pi - 1) * y) - Real.exp (-1 * y) := by
      rw [mul_sub, ← Real.exp_add, mul_one]; ring_nf
    rw [e]
    have h1 := Real.add_one_le_exp ((2 * Real.pi - 1) * y)
    have h2 : Real.exp (-1 * y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [Real.pi_gt_three]
  have hcont : ContinuousOn (fun y : ℝ => ((y * apKernel y : ℝ) : ℂ)) (Ioi 0) := by
    refine continuous_ofReal.comp_continuousOn (continuousOn_id.mul ?_)
    refine continuousOn_const.div (by fun_prop) fun y hy => ?_
    have : 0 < 2 * Real.pi * y := by have : (0 : ℝ) < y := hy; positivity
    linarith [Real.add_one_le_exp (2 * Real.pi * y)]
  exact Integrable.mono' (exp_neg_integrableOn_Ioi 0 one_pos)
    (hcont.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hb))

/-- **有限区间 Abel–Plana 公式（一步版）**。$g$ 在包含闭竖带 $\{x\le\operatorname{Re}w\le x+1\}$ 的开竖带上
全纯，在闭竖带上 $|g(w)|\le C(1+|\operatorname{Im}w|)$ 时，
$\int_x^{x+1}g-\frac{g(x)+g(x+1)}2=i\int_0^\infty\frac{(g(x+1+iy)-g(x+1-iy))-(g(x+iy)-g(x-iy))}{e^{2\pi y}-1}dy$。 -/
theorem abelPlana_step {g : ℂ → ℂ} {x : ℝ} (hg : ApHolo g x (x + 1)) (hgr : ApGrowth g x (x + 1)) :
    (∫ t in x..x + 1, g t) - (g x + g ((x : ℂ) + 1)) / 2 =
      I * ∫ y in Ioi (0 : ℝ), ((g ((x : ℂ) + 1 + y * I) - g ((x : ℂ) + 1 - y * I)) -
        (g (x + y * I) - g (x - y * I))) * (apKernel y : ℂ) := by
  have hg' := s5p_refl_holo hg
  have hgr' := s5p_refl_growth hgr
  have hU := s5p_upper_identity hg hgr
  have hL := s5p_upper_identity hg' hgr'
  have hle : x ≤ x + 1 := by linarith
  have iA := s5p_FU_integrableOn hg hgr (c := x + 1) ⟨hle, le_rfl⟩
  have iB := s5p_FU_integrableOn hg hgr (c := x) ⟨le_rfl, hle⟩
  have iA' := s5p_FU_integrableOn hg' hgr' (c := x + 1) ⟨hle, le_rfl⟩
  have iB' := s5p_FU_integrableOn hg' hgr' (c := x) ⟨le_rfl, hle⟩
  push_cast at iA iA'
  -- 实轴：两半竖带的实轴积分合成 $-\int u$
  have hcU : ContinuousOn (fun t : ℝ => s5pFU g x t) (uIcc x (x + 1)) := by
    intro t ht
    rw [uIcc_of_le hle] at ht
    exact ((s5p_FU_differentiableAt hg (by simpa using ht)).continuousAt.comp
      continuous_ofReal.continuousAt).continuousWithinAt
  have hcL : ContinuousOn (fun s : ℝ => s5pFU (s5pRefl g x) x ((2 * x + 1 - s : ℝ) : ℂ))
      (uIcc x (x + 1)) := by
    intro s hs
    rw [uIcc_of_le hle] at hs
    have hre : (((2 * x + 1 - s : ℝ) : ℂ)).re ∈ Icc x (x + 1) := by
      simp only [ofReal_re]; constructor <;> linarith [hs.1, hs.2]
    have hf : Continuous (fun s : ℝ => ((2 * x + 1 - s : ℝ) : ℂ)) := by fun_prop
    exact (ContinuousAt.comp (g := s5pFU (s5pRefl g x) x) (f := fun s : ℝ => ((2 * x + 1 - s : ℝ) : ℂ))
      (s5p_FU_differentiableAt hg' hre).continuousAt hf.continuousAt).continuousWithinAt
  have hsub := intervalIntegral.integral_comp_sub_left (a := x) (b := x + 1)
    (fun t : ℝ => s5pFU (s5pRefl g x) x t) (2 * x + 1)
  rw [show 2 * x + 1 - (x + 1) = x by ring, show 2 * x + 1 - x = x + 1 by ring] at hsub
  have hreal : (∫ t in x..x + 1, s5pFU g x t) + (∫ t in x..x + 1, s5pFU (s5pRefl g x) x t) =
      -((∫ t in x..x + 1, g t) - (g x + g ((x : ℂ) + 1)) / 2) := by
    rw [← hsub, ← intervalIntegral.integral_add (hcU.intervalIntegrable) (hcL.intervalIntegrable)]
    have hcongr : (∫ s in x..x + 1, (s5pFU g x s + s5pFU (s5pRefl g x) x ((2 * x + 1 - s : ℝ) : ℂ))) =
        ∫ s in x..x + 1, -s5pU g x s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (x + 1)] with s hs hsI
      rw [uIoc_of_le hle] at hsI
      exact s5p_FU_real_sum ⟨hsI.1, lt_of_le_of_ne hsI.2 hs⟩
    rw [hcongr, intervalIntegral.integral_neg]
    simp only [s5pU]
    rw [intervalIntegral.integral_sub (s5p_intervalIntegrable hg hle)
      (Continuous.intervalIntegrable (by fun_prop) _ _), s5p_integral_lin]
  -- 竖边：被积函数逐点合成
  have hvert : (∫ y in Ioi (0 : ℝ), ((g ((x : ℂ) + 1 + y * I) - g ((x : ℂ) + 1 - y * I)) -
        (g (x + y * I) - g (x - y * I))) * (apKernel y : ℂ)) =
      ∫ y in Ioi (0 : ℝ), (((s5pFU g x ((x : ℂ) + 1 + y * I) - s5pFU (s5pRefl g x) x (x + y * I)) -
        s5pFU g x (x + y * I)) + s5pFU (s5pRefl g x) x ((x : ℂ) + 1 + y * I)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 < y := hy
    rw [s5p_FU_vert hy0 _ (Or.inr rfl), s5p_FU_vert hy0 _ (Or.inl rfl), s5p_FU_vert hy0 _ (Or.inl rfl),
      s5p_FU_vert hy0 _ (Or.inr rfl), s5p_U_refl, s5p_U_refl,
      show 2 * (x : ℂ) + 1 - ((x : ℂ) + y * I) = (x : ℂ) + 1 - y * I by ring,
      show 2 * (x : ℂ) + 1 - ((x : ℂ) + 1 + y * I) = (x : ℂ) - y * I by ring]
    simp only [s5pU]
    ring
  have i1 : IntegrableOn (fun y : ℝ => s5pFU g x ((x : ℂ) + 1 + y * I) -
      s5pFU (s5pRefl g x) x (x + y * I)) (Ioi 0) := iA.sub iB'
  have i2 : IntegrableOn (fun y : ℝ => s5pFU g x ((x : ℂ) + 1 + y * I) -
      s5pFU (s5pRefl g x) x (x + y * I) - s5pFU g x (x + y * I)) (Ioi 0) := i1.sub iB
  rw [hvert, integral_add i2 iA', integral_sub i1 iB, integral_sub iA iB']
  linear_combination hreal - hU - hL

/-- $(g(c+iy)-g(c-iy))/(e^{2\pi y}-1)$ 在 $(0,\infty)$ 上可积（$c=x$ 或 $c=x+1$）。 -/
theorem s5p_diff_kernel_integrableOn {g : ℂ → ℂ} {x : ℝ} (hg : ApHolo g x (x + 1))
    (hgr : ApGrowth g x (x + 1)) (c : ℂ) (hc : c = x ∨ c = (x : ℂ) + 1) :
    IntegrableOn (fun y : ℝ => (g (c + y * I) - g (c - y * I)) * (apKernel y : ℂ)) (Ioi 0) := by
  have hg' := s5p_refl_holo hg
  have hgr' := s5p_refl_growth hgr
  have hle : x ≤ x + 1 := by linarith
  have iA := s5p_FU_integrableOn hg hgr (c := x + 1) ⟨hle, le_rfl⟩
  have iB := s5p_FU_integrableOn hg hgr (c := x) ⟨le_rfl, hle⟩
  have iA' := s5p_FU_integrableOn hg' hgr' (c := x + 1) ⟨hle, le_rfl⟩
  have iB' := s5p_FU_integrableOn hg' hgr' (c := x) ⟨le_rfl, hle⟩
  push_cast at iA iA'
  have iK := s5p_integrableOn_mul_kernel.const_mul (2 * I * (g ((x : ℂ) + 1) - g x))
  rcases hc with rfl | rfl
  · refine ((iB.sub iA').add iK).congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy0 : 0 < y := hy
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [s5p_FU_vert hy0 _ (Or.inl rfl), s5p_FU_vert hy0 _ (Or.inr rfl), s5p_U_refl,
      show 2 * (x : ℂ) + 1 - ((x : ℂ) + 1 + y * I) = (x : ℂ) - y * I by ring]
    simp only [s5pU]
    push_cast
    ring
  · refine ((iA.sub iB').add iK).congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy0 : 0 < y := hy
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [s5p_FU_vert hy0 _ (Or.inr rfl), s5p_FU_vert hy0 _ (Or.inl rfl), s5p_U_refl,
      show 2 * (x : ℂ) + 1 - ((x : ℂ) + y * I) = (x : ℂ) + 1 - y * I by ring]
    simp only [s5pU]
    push_cast
    ring

/-- Abel–Plana 原函数的一步差：$H_g(x+1)-H_g(x)=g(x)$。 -/
theorem apPrim_step {g : ℂ → ℂ} {w₀ x : ℝ} (hg : ApHolo g x (x + 1)) (hgr : ApGrowth g x (x + 1))
    (hw : IntervalIntegrable (fun t : ℝ => g t) volume w₀ x) :
    apPrim g w₀ (x + 1) - apPrim g w₀ x = g x := by
  have hle : x ≤ x + 1 := by linarith
  have hAP := abelPlana_step hg hgr
  have i0 := s5p_diff_kernel_integrableOn hg hgr _ (Or.inl rfl)
  have i1 := s5p_diff_kernel_integrableOn hg hgr _ (Or.inr rfl)
  have hsplit : (∫ t in w₀..x + 1, g t) = (∫ t in w₀..x, g t) + ∫ t in x..x + 1, g t :=
    (intervalIntegral.integral_add_adjacent_intervals hw (s5p_intervalIntegrable hg hle)).symm
  have hdiff : (∫ y in Ioi (0 : ℝ), ((g ((x : ℂ) + 1 + y * I) - g ((x : ℂ) + 1 - y * I)) -
        (g (x + y * I) - g (x - y * I))) * (apKernel y : ℂ)) =
      (∫ y in Ioi (0 : ℝ), (g ((x : ℂ) + 1 + y * I) - g ((x : ℂ) + 1 - y * I)) * (apKernel y : ℂ)) -
        ∫ y in Ioi (0 : ℝ), (g (x + y * I) - g (x - y * I)) * (apKernel y : ℂ) := by
    rw [← integral_sub i1 i0]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    ring
  unfold apPrim
  push_cast
  rw [hsplit]
  rw [hdiff] at hAP
  linear_combination hAP

theorem s5p_holo_mono {g : ℂ → ℂ} {a b a₂ b₂ : ℝ} (hg : ApHolo g a b) (ha : a ≤ a₂) (hb : b₂ ≤ b) :
    ApHolo g a₂ b₂ := by
  obtain ⟨a', b', h1, h2, hd⟩ := hg
  exact ⟨a', b', by linarith, by linarith, hd⟩

theorem s5p_growth_mono {g : ℂ → ℂ} {a b a₂ b₂ : ℝ} (hg : ApGrowth g a b) (ha : a ≤ a₂) (hb : b₂ ≤ b) :
    ApGrowth g a₂ b₂ := by
  obtain ⟨C, hC⟩ := hg
  exact ⟨C, fun z hz => hC z ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩

/-- 逐步相加：$H_g(x+n)-H_g(x)=\sum_{j=0}^{n-1}g(x+j)$。原稿第 225 行「平移端点」后用的就是这个形式。 -/
theorem apPrim_sum {g : ℂ → ℂ} {w₀ x : ℝ} (n : ℕ) (hg : ApHolo g x (x + n))
    (hgr : ApGrowth g x (x + n)) (hw : IntervalIntegrable (fun t : ℝ => g t) volume w₀ x) :
    apPrim g w₀ (x + n) - apPrim g w₀ x = ∑ j ∈ Finset.range n, g ((x : ℂ) + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hc : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
    rw [hc] at hg hgr
    have hg1 : ApHolo g x (x + n) := s5p_holo_mono hg le_rfl (by linarith)
    have hgr1 : ApGrowth g x (x + n) := s5p_growth_mono hgr le_rfl (by linarith)
    have hw' : IntervalIntegrable (fun t : ℝ => g t) volume w₀ (x + n) :=
      hw.trans (s5p_intervalIntegrable hg1 (by linarith))
    have hstep := apPrim_step (w₀ := w₀) (x := x + n)
      (s5p_holo_mono hg (by linarith) (by linarith)) (s5p_growth_mono hgr (by linarith) (by linarith)) hw'
    rw [Finset.sum_range_succ, ← ih hg1 hgr1, hc, ← add_assoc]
    push_cast at hstep ⊢
    linear_combination hstep

end LinearVolumeBound
