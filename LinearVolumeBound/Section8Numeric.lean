module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# 第 8 节引理 8.1 的数值与初等实分析部分（原稿第 591 至 658 行）

引理 8.1 的证明分两段：先反设管半径 $r\le r_0=\frac12\log 2$，用八块参数区域逐块推出 $S^2<1/3$，
与 Margulis 数 $\log 3$ 给出的 $S^2\ge 1/3$（式 (8.1)）矛盾；再用管面积函数 $h_1$ 的数值推出 $R>r_1$。

本文件只做不涉及双曲几何的部分：
- Margulis 数（第 599 行）与管面积定理（第 652 行）是文献定理，属于拓扑几何层，阶段 4 以文献公理接入。
  $X x$、$Y x$ 的坐标公式（第 607 行）是作者在双曲面模型里的计算，不是文献定理；阶段 4 要证明它，不当公理。
  这里把 $A,B,C$ 与 $S^2=A^2+(C\sin p-B\cos p)^2$ 当作给定的实数式。
- 第 613 至 650 行：恒等式、(8.2)、(8.3)、八块表、精确值与有理界，结论是「处处与 (8.1) 矛盾」。
- 第 652 行：$h_1(r_0)$、$h_1(r_1)$ 的值与 $2\pi L$ 的比较。
- 第 654 至 658 行附注的数值。

原稿第 595 至 597 行（同调核、两元不交换）与第 656 行的位移上界也是作者自己的论证：本文件对前者没有陈述，
对后者只证末尾的有理数不等式。原稿第 607 行说「绕公垂半转」，但它给出的 $Yx$ 坐标对应的是绕过公垂中点的角平分线半转
（推演与数值核对见 `docs/证明分析/推断登记.md`）；$S^2$ 的表达式与式 (8.1) 本身正确。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

/-! ### 记号 -/

/-- 长度阈值 $L=\frac12\log(4/3)$（原稿第 591 行）。 -/
noncomputable def lenL : ℝ := 1 / 2 * Real.log (4 / 3)

/-- $r_0=\frac12\log 2$（原稿第 613 行）。 -/
noncomputable def tubeR0 : ℝ := 1 / 2 * Real.log 2

/-- $r_1=\operatorname{artanh}(1/2)$（原稿第 652 行）。 -/
noncomputable def tubeR1 : ℝ := Real.artanh (1 / 2)

/-- $a_n=\cosh(nL)$（原稿第 613 行）。 -/
noncomputable def aN (n : ℕ) : ℝ := Real.cosh (n * lenL)

/-- $b_n=\sinh(nL)$（原稿第 613 行）。 -/
noncomputable def bN (n : ℕ) : ℝ := Real.sinh (n * lenL)

/-- $A=(\cosh(n\ell)-\cos(n\theta))\sinh r\cosh r$（原稿第 604 行）。 -/
noncomputable def coordA (n : ℕ) (ℓ θ r : ℝ) : ℝ :=
  (Real.cosh (n * ℓ) - Real.cos (n * θ)) * Real.sinh r * Real.cosh r

/-- $B=\sin(n\theta)\sinh r$（原稿第 604 行）。 -/
noncomputable def coordB (n : ℕ) (θ r : ℝ) : ℝ := Real.sin (n * θ) * Real.sinh r

/-- $C=\sinh(n\ell)\cosh r$（原稿第 604 行）。 -/
noncomputable def coordC (n : ℕ) (ℓ r : ℝ) : ℝ := Real.sinh (n * ℓ) * Real.cosh r

/-- $S^2=A^2+(C\sin p-B\cos p)^2$（原稿式 (8.1) 左端）。 -/
noncomputable def sSq (n : ℕ) (ℓ θ r p : ℝ) : ℝ :=
  coordA n ℓ θ r ^ 2 + (coordC n ℓ r * Real.sin p - coordB n θ r * Real.cos p) ^ 2

/-- 锚点：$p=0$ 时 $S^2=A^2+B^2$，$p=\pi/2$ 时 $S^2=A^2+C^2$（式 (8.1) 左端在两个特殊角的值）。 -/
theorem sSq_zero_pi_div_two (n : ℕ) (ℓ θ r : ℝ) :
    sSq n ℓ θ r 0 = coordA n ℓ θ r ^ 2 + coordB n θ r ^ 2 ∧
      sSq n ℓ θ r (π / 2) = coordA n ℓ θ r ^ 2 + coordC n ℓ r ^ 2 := by
  constructor
  · unfold sSq
    rw [Real.sin_zero, Real.cos_zero]
    ring
  · unfold sSq
    rw [Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring

/-- 两个非负数之差的平方不超过各自平方的较大者。 -/
private lemma sq_sub_le_max_sq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x - y) ^ 2 ≤ max (x ^ 2) (y ^ 2) := by
  rcases le_total y x with h | h
  · exact le_max_of_le_left (by nlinarith [mul_nonneg hy (by linarith : (0 : ℝ) ≤ 2 * x - y)])
  · exact le_max_of_le_right (by nlinarith [mul_nonneg hx (by linarith : (0 : ℝ) ≤ 2 * y - x)])

/-! ### 第 610、613 行 -/

/-- 「$\sinh^2(\frac12\log 3)=\frac13$」（式 (8.1) 右端）。 -/
theorem sinh_sq_half_log_three : Real.sinh (1 / 2 * Real.log 3) ^ 2 = 1 / 3 := by
  have hsq : Real.exp (1 / 2 * Real.log 3) ^ 2 = 3 := by
    rw [sq, ← Real.exp_add, show 1 / 2 * Real.log 3 + 1 / 2 * Real.log 3 = Real.log 3 by ring,
      Real.exp_log (by norm_num)]
  have hpos : 0 < Real.exp (1 / 2 * Real.log 3) := Real.exp_pos _
  have hmul : Real.exp (1 / 2 * Real.log 3) * (Real.exp (1 / 2 * Real.log 3))⁻¹ = 1 :=
    mul_inv_cancel₀ hpos.ne'
  have hinv : (Real.exp (1 / 2 * Real.log 3))⁻¹ = Real.exp (1 / 2 * Real.log 3) / 3 := by
    linear_combination (Real.exp (1 / 2 * Real.log 3) / 3) * hmul
      - ((Real.exp (1 / 2 * Real.log 3))⁻¹ / 3) * hsq
  rw [Real.sinh_eq, Real.exp_neg, hinv]
  linear_combination (1 / 9 : ℝ) * hsq

private lemma sqrt_two_mul_self : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

private lemma exp_tubeR0_eq : Real.exp tubeR0 = Real.sqrt 2 := by
  have hsq : Real.exp tubeR0 ^ 2 = 2 := by
    rw [sq, ← Real.exp_add, show tubeR0 + tubeR0 = Real.log 2 by unfold tubeR0; ring,
      Real.exp_log (by norm_num)]
  have h := Real.sqrt_sq (Real.exp_pos tubeR0).le
  rw [hsq] at h
  exact h.symm

private lemma sinh_cosh_tubeR0 :
    Real.sinh tubeR0 = Real.sqrt 2 / 4 ∧ Real.cosh tubeR0 = 3 * Real.sqrt 2 / 4 := by
  have hE := exp_tubeR0_eq
  have hinv : Real.exp (-tubeR0) = Real.sqrt 2 / 2 := by
    rw [Real.exp_neg, hE]
    have hmul : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 :=
      inv_mul_cancel₀ (by positivity : Real.sqrt 2 ≠ 0)
    linear_combination (Real.sqrt 2 / 2) * hmul - ((Real.sqrt 2)⁻¹ / 2) * sqrt_two_mul_self
  rw [Real.sinh_eq, Real.cosh_eq, hE, hinv]
  constructor <;> ring

/-- 由 $0\le r\le r_0$ 得 $\sinh r\le 1/(2\sqrt2)$、$\cosh r\le 3/(2\sqrt2)$（原稿第 613 行）。 -/
theorem sinh_cosh_le_of_le_r0 {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ tubeR0) :
    Real.sinh r ≤ 1 / (2 * Real.sqrt 2) ∧ Real.cosh r ≤ 3 / (2 * Real.sqrt 2) := by
  obtain ⟨hs, hc⟩ := sinh_cosh_tubeR0
  have e1 : 1 / (2 * Real.sqrt 2) = Real.sqrt 2 / 4 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith [sqrt_two_mul_self]
  have e2 : 3 / (2 * Real.sqrt 2) = 3 * Real.sqrt 2 / 4 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith [sqrt_two_mul_self]
  rw [e1, e2, ← hs, ← hc]
  exact ⟨Real.sinh_le_sinh.mpr h1,
    Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]; exact h1)⟩

/-- 由 $0\le r\le r_0$ 得 $\sinh^2 r\le 1/8$（原稿第 613 行 $\sinh r\le 1/(2\sqrt2)$ 的平方）。 -/
private lemma sinh_sq_le_eighth {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ tubeR0) :
    Real.sinh r ^ 2 ≤ 1 / 8 := by
  have hsh := (sinh_cosh_le_of_le_r0 h0 h1).1
  have hsh0 : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.mpr h0
  have hq2 : 1 / (2 * Real.sqrt 2) * (1 / (2 * Real.sqrt 2)) = 1 / 8 := by
    rw [div_mul_div_comm, one_mul, div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith [sqrt_two_mul_self]
  nlinarith [mul_le_mul hsh hsh hsh0 (hsh0.trans hsh)]

/-- 由 $0\le r\le r_0$ 得 $\cosh^2 r\le 9/8$。 -/
private lemma cosh_sq_le_nine_eighths {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ tubeR0) :
    Real.cosh r ^ 2 ≤ 9 / 8 := by
  rw [Real.cosh_sq]
  linarith [sinh_sq_le_eighth h0 h1]

/-- 「恒等式 $A^2+B^2+C^2=[\cosh(n\ell)+(\cosh(n\ell)-\cos(n\theta))\sinh^2 r]^2-1$」。 -/
theorem coord_sq_sum_eq (n : ℕ) (ℓ θ r : ℝ) :
    coordA n ℓ θ r ^ 2 + coordB n θ r ^ 2 + coordC n ℓ r ^ 2 =
      (Real.cosh (n * ℓ) + (Real.cosh (n * ℓ) - Real.cos (n * θ)) * Real.sinh r ^ 2) ^ 2 - 1 := by
  unfold coordA coordB coordC
  have e1 : Real.cosh r ^ 2 = Real.sinh r ^ 2 + 1 := Real.cosh_sq r
  have e2 : Real.sin (n * θ) ^ 2 + Real.cos (n * θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have e3 : Real.cosh (n * ℓ) ^ 2 = Real.sinh (n * ℓ) ^ 2 + 1 := Real.cosh_sq _
  linear_combination
    ((Real.cosh (n * ℓ) - Real.cos (n * θ)) ^ 2 * Real.sinh r ^ 2 + Real.sinh (n * ℓ) ^ 2) * e1
      + Real.sinh r ^ 2 * e2 - (Real.sinh r ^ 2 + 1) * e3

/-- 「及 $S^2\le A^2+B^2+C^2$」。 -/
theorem sSq_le_coord_sq_sum (n : ℕ) (ℓ θ r p : ℝ) :
    sSq n ℓ θ r p ≤ coordA n ℓ θ r ^ 2 + coordB n θ r ^ 2 + coordC n ℓ r ^ 2 := by
  unfold sSq
  have key : (coordC n ℓ r * Real.sin p - coordB n θ r * Real.cos p) ^ 2
      + (coordC n ℓ r * Real.cos p + coordB n θ r * Real.sin p) ^ 2
      = coordB n θ r ^ 2 + coordC n ℓ r ^ 2 := by
    have := Real.sin_sq_add_cos_sq p
    linear_combination (coordB n θ r ^ 2 + coordC n ℓ r ^ 2) * this
  nlinarith [sq_nonneg (coordC n ℓ r * Real.cos p + coordB n θ r * Real.sin p), key]

/-- $0\le\ell\le L$ 时 $\cosh(n\ell)\le a_n$、$0\le\sinh(n\ell)\le b_n$（原稿把 $\ell$ 换成 $L$ 时默认的单调性）。 -/
theorem cosh_sinh_le_of_le_L (n : ℕ) {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ lenL) :
    Real.cosh (n * ℓ) ≤ aN n ∧ 0 ≤ Real.sinh (n * ℓ) ∧ Real.sinh (n * ℓ) ≤ bN n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h0' : 0 ≤ (n : ℝ) * ℓ := mul_nonneg hn h0
  have h1' : (n : ℝ) * ℓ ≤ n * lenL := mul_le_mul_of_nonneg_left h1 hn
  refine ⟨?_, Real.sinh_nonneg_iff.mpr h0', Real.sinh_le_sinh.mpr h1'⟩
  exact Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg h0', abs_of_nonneg (h0'.trans h1')]; exact h1')

/-- 式 (8.2)：「若 $\cos(n\theta)\ge q$……得 $S^2\le\left(\frac{9a_n-q}{8}\right)^2-1$」。 -/
theorem sSq_le_eight_two (n : ℕ) {ℓ θ r p q : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ lenL) (hr0 : 0 ≤ r)
    (hr1 : r ≤ tubeR0) (hq : q ≤ Real.cos (n * θ)) :
    sSq n ℓ θ r p ≤ ((9 * aN n - q) / 8) ^ 2 - 1 := by
  have hS := sSq_le_coord_sq_sum n ℓ θ r p
  have hId := coord_sq_sum_eq n ℓ θ r
  have hc1 : 1 ≤ Real.cosh (n * ℓ) := Real.one_le_cosh _
  have hca : Real.cosh (n * ℓ) ≤ aN n := (cosh_sinh_le_of_le_L n hℓ0 hℓ1).1
  have hk1 : Real.cos (n * θ) ≤ 1 := Real.cos_le_one _
  have hs2 := sinh_sq_le_eighth hr0 hr1
  have hck0 : 0 ≤ Real.cosh (n * ℓ) - Real.cos (n * θ) := by linarith
  have hckq : Real.cosh (n * ℓ) - Real.cos (n * θ) ≤ aN n - q := by linarith
  have hA0 : 0 ≤ aN n - q := by linarith
  have hprod : (Real.cosh (n * ℓ) - Real.cos (n * θ)) * Real.sinh r ^ 2 ≤ (aN n - q) * (1 / 8) :=
    mul_le_mul hckq hs2 (sq_nonneg _) hA0
  have hX0 : 0 ≤ Real.cosh (n * ℓ) + (Real.cosh (n * ℓ) - Real.cos (n * θ)) * Real.sinh r ^ 2 := by
    have : 0 ≤ (Real.cosh (n * ℓ) - Real.cos (n * θ)) * Real.sinh r ^ 2 :=
      mul_nonneg hck0 (sq_nonneg _)
    linarith
  have hXY : Real.cosh (n * ℓ) + (Real.cosh (n * ℓ) - Real.cos (n * θ)) * Real.sinh r ^ 2
      ≤ (9 * aN n - q) / 8 := by linarith
  have hYX : (Real.cosh (n * ℓ) + (Real.cosh (n * ℓ) - Real.cos (n * θ)) * Real.sinh r ^ 2) ^ 2
      ≤ ((9 * aN n - q) / 8) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hXY) (add_nonneg hX0 (hX0.trans hXY))]
  linarith [hS, hId, hYX]

/-- 式 (8.3)：「若进一步满足 $v\sin(n\theta)\ge 0$，则 (8.1) 括号内两项同号相减，平方不超过各自平方的较大者」，
$v=\cos p$，$p\in[0,\pi]$。 -/
theorem sSq_le_eight_three (n : ℕ) {ℓ θ r p q : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ lenL) (hr0 : 0 ≤ r)
    (hr1 : r ≤ tubeR0) (hp0 : 0 ≤ p) (hp1 : p ≤ π) (hq : q ≤ Real.cos (n * θ))
    (hsign : 0 ≤ Real.cos p * Real.sin (n * θ)) :
    sSq n ℓ θ r p ≤ 9 / 64 * (aN n - q) ^ 2 +
      max (9 / 8 * bN n ^ 2 * (1 - Real.cos p ^ 2)) (Real.cos p ^ 2 / 8) := by
  have hc1 : 1 ≤ Real.cosh (n * ℓ) := Real.one_le_cosh _
  have hca : Real.cosh (n * ℓ) ≤ aN n := (cosh_sinh_le_of_le_L n hℓ0 hℓ1).1
  have hZ0 : 0 ≤ Real.sinh (n * ℓ) := (cosh_sinh_le_of_le_L n hℓ0 hℓ1).2.1
  have hZb : Real.sinh (n * ℓ) ≤ bN n := (cosh_sinh_le_of_le_L n hℓ0 hℓ1).2.2
  have hk1 : Real.cos (n * θ) ≤ 1 := Real.cos_le_one _
  have hw1 : Real.sin (n * θ) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (n * θ), sq_nonneg (Real.cos (n * θ))]
  have hs2 := sinh_sq_le_eighth hr0 hr1
  have hch2 := cosh_sq_le_nine_eighths hr0 hr1
  have hch0 : 0 ≤ Real.cosh r := (Real.cosh_pos r).le
  have hsh0 : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.mpr hr0
  have hsinp : 0 ≤ Real.sin p := Real.sin_nonneg_of_nonneg_of_le_pi hp0 hp1
  have hsin2 : Real.sin p ^ 2 = 1 - Real.cos p ^ 2 := Real.sin_sq p
  -- 第一项：A^2 的界
  have hck0 : 0 ≤ Real.cosh (n * ℓ) - Real.cos (n * θ) := by linarith
  have hckq : Real.cosh (n * ℓ) - Real.cos (n * θ) ≤ aN n - q := by linarith
  have hA2 : coordA n ℓ θ r ^ 2 ≤ 9 / 64 * (aN n - q) ^ 2 := by
    unfold coordA
    have h1 : (Real.sinh r * Real.cosh r) ^ 2 ≤ 9 / 64 := by
      rw [mul_pow]
      nlinarith [mul_le_mul hs2 (cosh_sq_le_nine_eighths hr0 hr1) (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    have h2 : (Real.cosh (n * ℓ) - Real.cos (n * θ)) ^ 2 ≤ (aN n - q) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hckq) (add_nonneg hck0 (hck0.trans hckq))]
    calc ((Real.cosh (n * ℓ) - Real.cos (n * θ)) * Real.sinh r * Real.cosh r) ^ 2
        = (Real.cosh (n * ℓ) - Real.cos (n * θ)) ^ 2 * (Real.sinh r * Real.cosh r) ^ 2 := by ring
      _ ≤ (Real.cosh (n * ℓ) - Real.cos (n * θ)) ^ 2 * (9 / 64) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ (aN n - q) ^ 2 * (9 / 64) := mul_le_mul_of_nonneg_right h2 (by norm_num)
      _ = 9 / 64 * (aN n - q) ^ 2 := by ring
  -- 第二项：(C sin p - B cos p)^2 的界
  have hx0 : 0 ≤ coordC n ℓ r * Real.sin p :=
    mul_nonneg (mul_nonneg hZ0 hch0) hsinp
  have hy0 : 0 ≤ coordB n θ r * Real.cos p := by
    have e : coordB n θ r * Real.cos p = (Real.cos p * Real.sin (n * θ)) * Real.sinh r := by
      unfold coordB; ring
    rw [e]
    exact mul_nonneg hsign hsh0
  have hx2 : (coordC n ℓ r * Real.sin p) ^ 2 ≤ 9 / 8 * bN n ^ 2 * (1 - Real.cos p ^ 2) := by
    have hZ2 : Real.sinh (n * ℓ) ^ 2 ≤ bN n ^ 2 := by nlinarith
    have hZh : Real.sinh (n * ℓ) ^ 2 * Real.cosh r ^ 2 ≤ bN n ^ 2 * (9 / 8) :=
      mul_le_mul hZ2 (cosh_sq_le_nine_eighths hr0 hr1) (sq_nonneg _) (sq_nonneg _)
    have e : (coordC n ℓ r * Real.sin p) ^ 2
        = (Real.sinh (n * ℓ) ^ 2 * Real.cosh r ^ 2) * Real.sin p ^ 2 := by
      unfold coordC; ring
    rw [e, hsin2]
    have := mul_le_mul_of_nonneg_right hZh
      (by nlinarith [sq_nonneg (Real.sin p)] : (0 : ℝ) ≤ 1 - Real.cos p ^ 2)
    nlinarith [this]
  have hy2 : (coordB n θ r * Real.cos p) ^ 2 ≤ Real.cos p ^ 2 / 8 := by
    have hBc : Real.sin (n * θ) ^ 2 * Real.sinh r ^ 2 ≤ 1 / 8 :=
      by nlinarith [mul_le_mul hw1 hs2 (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
    have e : (coordB n θ r * Real.cos p) ^ 2
        = (Real.sin (n * θ) ^ 2 * Real.sinh r ^ 2) * Real.cos p ^ 2 := by
      unfold coordB; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hBc (sq_nonneg (Real.cos p))
    linarith
  have hmax := sq_sub_le_max_sq_of_nonneg hx0 hy0
  have hmax' : max ((coordC n ℓ r * Real.sin p) ^ 2) ((coordB n θ r * Real.cos p) ^ 2)
      ≤ max (9 / 8 * bN n ^ 2 * (1 - Real.cos p ^ 2)) (Real.cos p ^ 2 / 8) :=
    max_le_max hx2 hy2
  unfold sSq
  linarith [hA2, hmax, hmax']

/-! ### 第 638 行：$\cos(n\theta)$ 与 $\sin(n\theta)/\sin\theta$ 写成 $u=-\cos\theta$ 的多项式 -/

/-- 「$\cos(n\theta)$ 依次为 $-u$、$2u^2-1$、$3u-4u^3$、$1-8u^2+8u^4$」。 -/
theorem cos_mul_eq_poly (θ : ℝ) :
    Real.cos (1 * θ) = -(-Real.cos θ) ∧
    Real.cos (2 * θ) = 2 * (-Real.cos θ) ^ 2 - 1 ∧
    Real.cos (3 * θ) = 3 * (-Real.cos θ) - 4 * (-Real.cos θ) ^ 3 ∧
    Real.cos (4 * θ) = 1 - 8 * (-Real.cos θ) ^ 2 + 8 * (-Real.cos θ) ^ 4 := by
  refine ⟨by ring_nf, ?_, ?_, ?_⟩
  · rw [Real.cos_two_mul]; ring
  · rw [Real.cos_three_mul]; ring
  · have h : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
    rw [h, Real.cos_two_mul, Real.cos_two_mul]; ring

/-- 「$\sin(n\theta)/\sin\theta$ 依次为 $1$、$-2u$、$4u^2-1$、$4u(1-2u^2)$」，写成乘积形式，$\sin\theta=0$ 时也成立
（原稿「按连续性处理」）。 -/
theorem sin_mul_eq_poly (θ : ℝ) :
    Real.sin (1 * θ) = Real.sin θ * 1 ∧
    Real.sin (2 * θ) = Real.sin θ * (-2 * (-Real.cos θ)) ∧
    Real.sin (3 * θ) = Real.sin θ * (4 * (-Real.cos θ) ^ 2 - 1) ∧
    Real.sin (4 * θ) = Real.sin θ * (4 * (-Real.cos θ) * (1 - 2 * (-Real.cos θ) ^ 2)) := by
  refine ⟨by ring_nf, ?_, ?_, ?_⟩
  · rw [Real.sin_two_mul]; ring
  · rw [Real.sin_three_mul]
    linear_combination (-4 * Real.sin θ) * Real.sin_sq_add_cos_sq θ
  · have h : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
    rw [h, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]; ring

/-! ### 第 627 至 638 行：八块表的余弦下界与符号条件（「可直接核验」） -/

/-- 表第 1 行：$u\in[-1,1/8]$，$n=1$，$-u\ge -1/8$。 -/
theorem block1_cos {u : ℝ} (h : u ≤ 1 / 8) : -1 / 8 ≤ -u := by
  linarith

/-- 表第 2 行：$u\in[1/4,2/3]$，$n=3$，$3u-4u^3\ge 11/16$。 -/
theorem block2_cos {u : ℝ} (h0 : 1 / 4 ≤ u) (h1 : u ≤ 2 / 3) : 11 / 16 ≤ 3 * u - 4 * u ^ 3 := by
  have hq : (0 : ℝ) ≤ 11 / 4 - u - 4 * u ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h0) hq]

/-- 表第 3 行：$u\in[4/5,1]$，$n=2$，$2u^2-1\ge 7/25$。 -/
theorem block3_cos {u : ℝ} (h0 : 4 / 5 ≤ u) : 7 / 25 ≤ 2 * u ^ 2 - 1 := by
  nlinarith

/-- 表第 4 行：$u\in[1/8,1/4]$、$v\in[-1,0]$，$n=3$：$3u-4u^3\ge 1/3$，且 $v(4u^2-1)\ge 0$。 -/
theorem block4 {u v : ℝ} (h0 : 1 / 8 ≤ u) (h1 : u ≤ 1 / 4) (hv : v ≤ 0) :
    1 / 3 ≤ 3 * u - 4 * u ^ 3 ∧ 0 ≤ v * (4 * u ^ 2 - 1) := by
  have hu2 : u ^ 2 ≤ 1 / 16 := by nlinarith
  have hu3 : u ^ 3 ≤ u / 16 := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  nlinarith [mul_nonneg (neg_nonneg.2 hv) (show (0 : ℝ) ≤ 1 - 4 * u ^ 2 by nlinarith)]

/-- 表第 5 行：$u\in[1/8,1/4]$、$v\in[0,3/4]$，$n=1$：$-u\ge -1/4$，且 $v\cdot 1\ge 0$。 -/
theorem block5 {u v : ℝ} (h1 : u ≤ 1 / 4) (hv : 0 ≤ v) : -1 / 4 ≤ -u ∧ 0 ≤ v * 1 := by
  exact ⟨by linarith, by rw [mul_one]; exact hv⟩

/-- 表第 6 行：$u\in[1/8,1/4]$、$v\in[3/4,1]$，$n=4$：$1-8u^2+8u^4\ge 1/2$，且 $v\cdot 4u(1-2u^2)\ge 0$。 -/
theorem block6 {u v : ℝ} (h0 : 1 / 8 ≤ u) (h1 : u ≤ 1 / 4) (hv : 0 ≤ v) :
    1 / 2 ≤ 1 - 8 * u ^ 2 + 8 * u ^ 4 ∧ 0 ≤ v * (4 * u * (1 - 2 * u ^ 2)) := by
  have hu2 : u ^ 2 ≤ 1 / 16 := by nlinarith
  have hu2' : 0 ≤ u ^ 2 := sq_nonneg u
  refine ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hu2) hu2'], ?_⟩
  have h2 : 0 ≤ 4 * u * (1 - 2 * u ^ 2) := by
    apply mul_nonneg
    · linarith
    · linarith
  exact mul_nonneg hv h2

/-- 表第 7 行：$u\in[2/3,4/5]$、$v\in[-1,0]$，$n=2$：$2u^2-1\ge -1/9$，且 $v(-2u)\ge 0$。 -/
theorem block7 {u v : ℝ} (h0 : 2 / 3 ≤ u) (hv : v ≤ 0) :
    -1 / 9 ≤ 2 * u ^ 2 - 1 ∧ 0 ≤ v * (-2 * u) := by
  have hu : (0 : ℝ) ≤ u := by linarith
  refine ⟨by nlinarith, ?_⟩
  nlinarith [mul_nonneg (neg_nonneg.2 hv) hu]

/-- 表第 8 行：$u\in[2/3,4/5]$、$v\in[0,1]$，$n=3$：$3u-4u^3\ge 1/3$，且 $v(4u^2-1)\ge 0$。 -/
theorem block8 {u v : ℝ} (h0 : 2 / 3 ≤ u) (h1 : u ≤ 4 / 5) (hv : 0 ≤ v) :
    1 / 3 ≤ 3 * u - 4 * u ^ 3 ∧ 0 ≤ v * (4 * u ^ 2 - 1) := by
  have hu0 : (0 : ℝ) ≤ 4 / 5 - u := by linarith
  have hbr : (0 : ℝ) ≤ 4 * (u ^ 2 + u * (4 / 5) + 16 / 25) - 3 := by nlinarith
  refine ⟨by nlinarith [mul_nonneg hu0 hbr], ?_⟩
  exact mul_nonneg hv (by nlinarith)

/-- 「将参数正方形 $(u,v)\in[-1,1]^2$ 划分为如下八块」：八块覆盖整个正方形。 -/
theorem blocks_cover {u v : ℝ} (hu0 : -1 ≤ u) (hu1 : u ≤ 1) (hv0 : -1 ≤ v) (hv1 : v ≤ 1) :
    u ≤ 1 / 8 ∨ (1 / 4 ≤ u ∧ u ≤ 2 / 3) ∨ 4 / 5 ≤ u ∨
    (1 / 8 ≤ u ∧ u ≤ 1 / 4 ∧ v ≤ 0) ∨ (1 / 8 ≤ u ∧ u ≤ 1 / 4 ∧ 0 ≤ v ∧ v ≤ 3 / 4) ∨
    (1 / 8 ≤ u ∧ u ≤ 1 / 4 ∧ 3 / 4 ≤ v) ∨ (2 / 3 ≤ u ∧ u ≤ 4 / 5 ∧ v ≤ 0) ∨
    (2 / 3 ≤ u ∧ u ≤ 4 / 5 ∧ 0 ≤ v) := by
  rcases le_total u (1 / 8) with h1 | h1
  · exact Or.inl h1
  rcases le_total u (1 / 4) with h2 | h2
  · rcases le_total v 0 with h3 | h3
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))
    rcases le_total v (3 / 4) with h4 | h4
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h4⟩)))))
  rcases le_total u (2 / 3) with h3 | h3
  · exact Or.inr (Or.inl ⟨h2, h3⟩)
  rcases le_total u (4 / 5) with h4 | h4
  · rcases le_total v 0 with h5 | h5
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4, h5⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, h4, h5⟩))))))
  · exact Or.inr (Or.inr (Or.inl h4))

/-! ### 第 638 至 648 行：精确值与有理界 -/

private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma sqrt3_bounds : (171 / 100 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 174 / 100 := by
  have h := sqrt3_sq
  have h0 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

private lemma lenL_nonneg : 0 ≤ lenL :=
  mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))

private lemma bN_nonneg (n : ℕ) : 0 ≤ bN n :=
  Real.sinh_nonneg_iff.mpr (mul_nonneg (Nat.cast_nonneg n) lenL_nonneg)

private lemma aN_ge_one (n : ℕ) : 1 ≤ aN n := Real.one_le_cosh _

private lemma exp_lenL_sq : Real.exp lenL ^ 2 = 4 / 3 := by
  rw [sq, ← Real.exp_add, show lenL + lenL = Real.log (4 / 3) by unfold lenL; ring,
    Real.exp_log (by norm_num)]

private lemma exp_lenL_eq : Real.exp lenL = 2 * Real.sqrt 3 / 3 := by
  have hsq : Real.exp lenL ^ 2 = (2 * Real.sqrt 3 / 3) ^ 2 := by
    rw [exp_lenL_sq]
    linear_combination (-(4 / 9 : ℝ)) * sqrt3_sq
  exact (pow_left_inj₀ (Real.exp_pos _).le (by positivity) two_ne_zero).mp hsq

private lemma inv_exp_lenL_eq : (2 * Real.sqrt 3 / 3)⁻¹ = Real.sqrt 3 / 2 :=
  inv_eq_of_mul_eq_one_right (by linear_combination (1 / 3 : ℝ) * sqrt3_sq)

private lemma cosh_lenL : Real.cosh lenL = 7 * Real.sqrt 3 / 12 := by
  rw [Real.cosh_eq, Real.exp_neg, exp_lenL_eq, inv_exp_lenL_eq]
  ring

private lemma sinh_lenL : Real.sinh lenL = Real.sqrt 3 / 12 := by
  rw [Real.sinh_eq, Real.exp_neg, exp_lenL_eq, inv_exp_lenL_eq]
  ring

private lemma cosh_two_lenL : Real.cosh (2 * lenL) = 25 / 24 := by
  rw [Real.cosh_two_mul, cosh_lenL, sinh_lenL]
  linear_combination (50 / 144 : ℝ) * sqrt3_sq

private lemma sinh_two_lenL : Real.sinh (2 * lenL) = 7 / 24 := by
  rw [Real.sinh_two_mul, cosh_lenL, sinh_lenL]
  linear_combination (14 / 144 : ℝ) * sqrt3_sq

private lemma aN1_eq : aN 1 = 7 * Real.sqrt 3 / 12 := by
  unfold aN
  rw [Nat.cast_one, one_mul, cosh_lenL]

private lemma aN2_eq : aN 2 = 25 / 24 := by
  unfold aN
  rw [Nat.cast_ofNat]
  exact cosh_two_lenL

private lemma aN3_eq : aN 3 = 91 * Real.sqrt 3 / 144 := by
  unfold aN
  rw [Nat.cast_ofNat, Real.cosh_three_mul, cosh_lenL]
  linear_combination (343 / 432 * Real.sqrt 3) * sqrt3_sq

private lemma aN4_eq : aN 4 = 337 / 288 := by
  unfold aN
  rw [show ((4 : ℕ) : ℝ) * lenL = 2 * (2 * lenL) by push_cast; ring, Real.cosh_two_mul,
    cosh_two_lenL, sinh_two_lenL]
  norm_num

private lemma bN1_eq : bN 1 = Real.sqrt 3 / 12 := by
  unfold bN
  rw [Nat.cast_one, one_mul, sinh_lenL]

private lemma bN2_eq : bN 2 = 7 / 24 := by
  unfold bN
  rw [Nat.cast_ofNat]
  exact sinh_two_lenL

private lemma bN3_eq : bN 3 = 37 * Real.sqrt 3 / 144 := by
  unfold bN
  rw [Nat.cast_ofNat, Real.sinh_three_mul, sinh_lenL]
  linear_combination (Real.sqrt 3 / 432) * sqrt3_sq

private lemma bN4_eq : bN 4 = 175 / 288 := by
  unfold bN
  rw [show ((4 : ℕ) : ℝ) * lenL = 2 * (2 * lenL) by push_cast; ring, Real.sinh_two_mul,
    cosh_two_lenL, sinh_two_lenL]
  norm_num

/-- 「因 $e^L=2/\sqrt3$」。 -/
theorem exp_lenL : Real.exp lenL = 2 / Real.sqrt 3 := by
  have hs0 : 0 < Real.sqrt 3 := by positivity
  rw [exp_lenL_eq, eq_div_iff hs0.ne']
  linear_combination (2 / 3 : ℝ) * sqrt3_sq

/-- 「有精确值」$(a_1,a_2,a_3,a_4)=\left(\frac{7}{4\sqrt3},\frac{25}{24},\frac{91}{48\sqrt3},\frac{337}{288}\right)$。 -/
theorem aN_values :
    aN 1 = 7 / (4 * Real.sqrt 3) ∧ aN 2 = 25 / 24 ∧ aN 3 = 91 / (48 * Real.sqrt 3) ∧ aN 4 = 337 / 288 := by
  have hs0 : 0 < Real.sqrt 3 := by positivity
  refine ⟨?_, aN2_eq, ?_, aN4_eq⟩
  · rw [aN1_eq, eq_div_iff (by positivity)]
    linear_combination (7 / 3 : ℝ) * sqrt3_sq
  · rw [aN3_eq, eq_div_iff (by positivity)]
    linear_combination (91 / 3 : ℝ) * sqrt3_sq

/-- $(b_1,b_2,b_3,b_4)=\left(\frac{1}{4\sqrt3},\frac{7}{24},\frac{37}{48\sqrt3},\frac{175}{288}\right)$。 -/
theorem bN_values :
    bN 1 = 1 / (4 * Real.sqrt 3) ∧ bN 2 = 7 / 24 ∧ bN 3 = 37 / (48 * Real.sqrt 3) ∧ bN 4 = 175 / 288 := by
  have hs0 : 0 < Real.sqrt 3 := by positivity
  refine ⟨?_, bN2_eq, ?_, bN4_eq⟩
  · rw [bN1_eq, eq_div_iff (by positivity)]
    linear_combination (1 / 3 : ℝ) * sqrt3_sq
  · rw [bN3_eq, eq_div_iff (by positivity)]
    linear_combination (37 / 3 : ℝ) * sqrt3_sq

/-- 「前三行直接验证 $9a_n-q<16/\sqrt3$」：第 1、2、3 行的 $(n,q)$ 分别是 $(1,-1/8)$、$(3,11/16)$、$(2,7/25)$。 -/
theorem rows_one_to_three :
    9 * aN 1 - (-1 / 8) < 16 / Real.sqrt 3 ∧ 9 * aN 3 - 11 / 16 < 16 / Real.sqrt 3 ∧
      9 * aN 2 - 7 / 25 < 16 / Real.sqrt 3 := by
  obtain ⟨hl, hu⟩ := sqrt3_bounds
  have hs0 : 0 < Real.sqrt 3 := by positivity
  have hinv : (16 : ℝ) / Real.sqrt 3 = 16 * Real.sqrt 3 / 3 := by
    rw [div_eq_div_iff hs0.ne' (by norm_num)]
    linear_combination (-16 : ℝ) * sqrt3_sq
  rw [hinv, aN1_eq, aN3_eq, aN2_eq]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- 「由 (8.2) 得 $S^2<1/3$」：$0<9a_n-q<16/\sqrt3$ 时 $\left(\frac{9a_n-q}{8}\right)^2-1<\frac13$。 -/
theorem eight_two_lt {x : ℝ} (h0 : 0 < x) (h1 : x < 16 / Real.sqrt 3) : (x / 8) ^ 2 - 1 < 1 / 3 := by
  have hs0 : 0 < Real.sqrt 3 := by positivity
  have h2 : x * Real.sqrt 3 < 16 := by
    rw [lt_div_iff₀ hs0] at h1
    exact h1
  have h3 : (x * Real.sqrt 3) ^ 2 = 3 * x ^ 2 := by
    rw [mul_pow, sqrt3_sq]; ring
  have hpos : (0 : ℝ) < 16 + x * Real.sqrt 3 := by linarith [mul_pos h0 hs0]
  nlinarith [mul_pos (sub_pos.2 h2) hpos]

/-- 「后五行代入有理上界 $a_n<(33/32,17/16,11/10,6/5)_n$ 与 $b_n<(1/6,1/3,9/20,5/8)_n$」。 -/
theorem aN_bN_rational_bounds :
    aN 1 < 33 / 32 ∧ aN 2 < 17 / 16 ∧ aN 3 < 11 / 10 ∧ aN 4 < 6 / 5 ∧
    bN 1 < 1 / 6 ∧ bN 2 < 1 / 3 ∧ bN 3 < 9 / 20 ∧ bN 4 < 5 / 8 := by
  obtain ⟨hl, hu⟩ := sqrt3_bounds
  rw [aN1_eq, aN2_eq, aN3_eq, aN4_eq, bN1_eq, bN2_eq, bN3_eq, bN4_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- 「式 (8.3) 对应 $n=1,2,3,4$ 的右端依次不超过」所列四个数：后五行逐块，(8.3) 右端不超过所列值。
$n=1$（第 5 行，$q=-1/4$，$v\in[0,3/4]$）。 -/
theorem eight_three_rhs_one {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 3 / 4) :
    9 / 64 * (aN 1 - (-1 / 4)) ^ 2 + max (9 / 8 * bN 1 ^ 2 * (1 - v ^ 2)) (v ^ 2 / 8) ≤
      9 / 64 * (33 / 32 + 1 / 4) ^ 2 + 9 / 128 := by
  have ha1 : aN 1 < 33 / 32 := aN_bN_rational_bounds.1
  have hb1 : bN 1 < 1 / 6 := aN_bN_rational_bounds.2.2.2.2.1
  have hb0 := bN_nonneg 1
  have ha0 := aN_ge_one 1
  have hx : aN 1 - (-1 / 4) ≤ 33 / 32 + 1 / 4 := by linarith
  have hx0 : 0 ≤ aN 1 - (-1 / 4) := by linarith
  have hsq : (aN 1 - (-1 / 4)) ^ 2 ≤ (33 / 32 + 1 / 4) ^ 2 := by
    nlinarith [mul_le_mul hx hx hx0 (by norm_num : (0 : ℝ) ≤ 33 / 32 + 1 / 4)]
  have hb2 : bN 1 ^ 2 ≤ 1 / 36 := by
    nlinarith [mul_le_mul hb1.le hb1.le hb0 (by norm_num : (0 : ℝ) ≤ 1 / 6)]
  have hv2 : v ^ 2 ≤ 9 / 16 := by nlinarith
  have h1v : 1 - v ^ 2 ≤ 1 := by nlinarith
  have h1v0 : 0 ≤ 1 - v ^ 2 := by nlinarith
  have hA : 9 / 8 * bN 1 ^ 2 * (1 - v ^ 2) ≤ 9 / 128 := by
    nlinarith [mul_le_mul hb2 h1v h1v0 (by norm_num : (0 : ℝ) ≤ 1 / 36)]
  have hB : v ^ 2 / 8 ≤ 9 / 128 := by linarith
  linarith [max_le hA hB, hsq]

/-- $n=2$，对应原稿表第 7 行（$q=-1/9$，$v\in[-1,0]$）。陈述把 $q$ 放宽到 $-1/9\le q\le a_2$、把 $v$ 放宽到 $[-1,1]$，证的是这个更宽的范围。 -/
theorem eight_three_rhs_two {q v : ℝ} (hq : -1 / 9 ≤ q) (hqa : q ≤ aN 2) (hv0 : -1 ≤ v) (hv1 : v ≤ 1) :
    9 / 64 * (aN 2 - q) ^ 2 + max (9 / 8 * bN 2 ^ 2 * (1 - v ^ 2)) (v ^ 2 / 8) ≤
      9 / 64 * (17 / 16 + 1 / 9) ^ 2 + 1 / 8 := by
  have ha2 : aN 2 < 17 / 16 := by rw [aN2_eq]; norm_num
  have hb2 : bN 2 < 1 / 3 := by rw [bN2_eq]; norm_num
  have hb0 := bN_nonneg 2
  have ha0 := aN_ge_one 2
  have hx : aN 2 - q ≤ 17 / 16 + 1 / 9 := by linarith
  have hx0 : 0 ≤ aN 2 - q := by linarith
  have hsq : (aN 2 - q) ^ 2 ≤ (17 / 16 + 1 / 9) ^ 2 := by
    nlinarith [mul_le_mul hx hx hx0 (by norm_num : (0 : ℝ) ≤ 17 / 16 + 1 / 9)]
  have hbsq : bN 2 ^ 2 ≤ 1 / 9 := by
    nlinarith [mul_le_mul hb2.le hb2.le hb0 (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have h1v : 1 - v ^ 2 ≤ 1 := by nlinarith
  have h1v0 : 0 ≤ 1 - v ^ 2 := by nlinarith
  have hA : 9 / 8 * bN 2 ^ 2 * (1 - v ^ 2) ≤ 1 / 8 := by
    nlinarith [mul_le_mul hbsq h1v h1v0 (by norm_num : (0 : ℝ) ≤ 1 / 9)]
  have hB : v ^ 2 / 8 ≤ 1 / 8 := by nlinarith
  linarith [max_le hA hB, hsq]

/-- $n=3$（第 4、8 行，$q=1/3$，$v\in[-1,1]$）。 -/
theorem eight_three_rhs_three {v : ℝ} (hv0 : -1 ≤ v) (hv1 : v ≤ 1) :
    9 / 64 * (aN 3 - 1 / 3) ^ 2 + max (9 / 8 * bN 3 ^ 2 * (1 - v ^ 2)) (v ^ 2 / 8) ≤
      9 / 64 * (11 / 10 - 1 / 3) ^ 2 + 9 / 8 * (9 / 20) ^ 2 := by
  have ha3 : aN 3 < 11 / 10 := by rw [aN3_eq]; linarith [sqrt3_bounds.2]
  have hb3 : bN 3 < 9 / 20 := by rw [bN3_eq]; linarith [sqrt3_bounds.2]
  have hb0 := bN_nonneg 3
  have ha0 := aN_ge_one 3
  have hx : aN 3 - 1 / 3 ≤ 11 / 10 - 1 / 3 := by linarith
  have hx0 : 0 ≤ aN 3 - 1 / 3 := by linarith
  have hsq : (aN 3 - 1 / 3) ^ 2 ≤ (11 / 10 - 1 / 3) ^ 2 := by
    nlinarith [mul_le_mul hx hx hx0 (by norm_num : (0 : ℝ) ≤ 11 / 10 - 1 / 3)]
  have hbsq : bN 3 ^ 2 ≤ (9 / 20) ^ 2 := by
    nlinarith [mul_le_mul hb3.le hb3.le hb0 (by norm_num : (0 : ℝ) ≤ 9 / 20)]
  have h1v : 1 - v ^ 2 ≤ 1 := by nlinarith
  have h1v0 : 0 ≤ 1 - v ^ 2 := by nlinarith
  have hA : 9 / 8 * bN 3 ^ 2 * (1 - v ^ 2) ≤ 9 / 8 * (9 / 20) ^ 2 := by
    nlinarith [mul_le_mul hbsq h1v h1v0 (by norm_num : (0 : ℝ) ≤ (9 / 20) ^ 2)]
  have hB : v ^ 2 / 8 ≤ 9 / 8 * (9 / 20) ^ 2 := by nlinarith
  linarith [max_le hA hB, hsq]

/-- $n=4$（第 6 行，$q=1/2$，$v\in[3/4,1]$）。 -/
theorem eight_three_rhs_four {v : ℝ} (hv0 : 3 / 4 ≤ v) (hv1 : v ≤ 1) :
    9 / 64 * (aN 4 - 1 / 2) ^ 2 + max (9 / 8 * bN 4 ^ 2 * (1 - v ^ 2)) (v ^ 2 / 8) ≤
      9 / 64 * (6 / 5 - 1 / 2) ^ 2 + 9 / 8 * (5 / 8) ^ 2 * (7 / 16) := by
  have ha4 : aN 4 < 6 / 5 := by rw [aN4_eq]; norm_num
  have hb4 : bN 4 < 5 / 8 := by rw [bN4_eq]; norm_num
  have hb0 := bN_nonneg 4
  have ha0 := aN_ge_one 4
  have hx : aN 4 - 1 / 2 ≤ 6 / 5 - 1 / 2 := by linarith
  have hx0 : 0 ≤ aN 4 - 1 / 2 := by linarith
  have hsq : (aN 4 - 1 / 2) ^ 2 ≤ (6 / 5 - 1 / 2) ^ 2 := by
    nlinarith [mul_le_mul hx hx hx0 (by norm_num : (0 : ℝ) ≤ 6 / 5 - 1 / 2)]
  have hbsq : bN 4 ^ 2 ≤ (5 / 8) ^ 2 := by
    nlinarith [mul_le_mul hb4.le hb4.le hb0 (by norm_num : (0 : ℝ) ≤ 5 / 8)]
  have hv2 : 9 / 16 ≤ v ^ 2 := by nlinarith
  have h1v : 1 - v ^ 2 ≤ 7 / 16 := by linarith
  have h1v0 : 0 ≤ 1 - v ^ 2 := by nlinarith
  have hA : 9 / 8 * bN 4 ^ 2 * (1 - v ^ 2) ≤ 9 / 8 * (5 / 8) ^ 2 * (7 / 16) := by
    nlinarith [mul_le_mul hbsq h1v h1v0 (by norm_num : (0 : ℝ) ≤ (5 / 8) ^ 2)]
  have hv1' : v ^ 2 ≤ 1 := by nlinarith
  have hB : v ^ 2 / 8 ≤ 9 / 8 * (5 / 8) ^ 2 * (7 / 16) := by nlinarith
  linarith [max_le hA hB, hsq]

/-- 「均小于 $13/40<1/3$」。 -/
theorem eight_three_values_lt :
    9 / 64 * (33 / 32 + 1 / 4 : ℝ) ^ 2 + 9 / 128 < 13 / 40 ∧
    9 / 64 * (17 / 16 + 1 / 9 : ℝ) ^ 2 + 1 / 8 < 13 / 40 ∧
    9 / 64 * (11 / 10 - 1 / 3 : ℝ) ^ 2 + 9 / 8 * (9 / 20) ^ 2 < 13 / 40 ∧
    9 / 64 * (6 / 5 - 1 / 2 : ℝ) ^ 2 + 9 / 8 * (5 / 8) ^ 2 * (7 / 16) < 13 / 40 ∧
    (13 / 40 : ℝ) < 1 / 3 := by
  norm_num

/-- 符号条件的化约：$\sin\theta\ge0$ 且 $v\,X\ge0$ 时 $v\cdot(\sin\theta\cdot X)\ge0$。 -/
private lemma sign_mul_sin_aux {p θ X : ℝ} (hs : 0 ≤ Real.sin θ) (hX : 0 ≤ Real.cos p * X) :
    0 ≤ Real.cos p * (Real.sin θ * X) := by
  have e : Real.cos p * (Real.sin θ * X) = Real.sin θ * (Real.cos p * X) := by ring
  rw [e]
  exact mul_nonneg hs hX

/-- 「处处与 (8.1) 矛盾。因此最大嵌入管半径 $R\ge r_0$」的数值内容：$0\le\ell\le L$、$0\le r\le r_0$ 时，
对每个 $\theta,p\in[0,\pi]$，总有某个 $n\in\{1,2,3,4\}$ 使 $S^2<1/3$。 -/
theorem exists_sSq_lt (ℓ r θ p : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ lenL) (hr0 : 0 ≤ r) (hr1 : r ≤ tubeR0)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ π) (hp0 : 0 ≤ p) (hp1 : p ≤ π) :
    ∃ n ∈ ({1, 2, 3, 4} : Finset ℕ), sSq n ℓ θ r p < 1 / 3 := by
  have hu0 : -1 ≤ -Real.cos θ := by linarith [Real.cos_le_one θ]
  have hu1 : -Real.cos θ ≤ 1 := by linarith [Real.neg_one_le_cos θ]
  have hv0 : -1 ≤ Real.cos p := Real.neg_one_le_cos p
  have hv1 : Real.cos p ≤ 1 := Real.cos_le_one p
  have hsθ : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθ1
  have hcov := blocks_cover hu0 hu1 hv0 hv1
  obtain ⟨hA, hB, hC, hD, hE⟩ := eight_three_values_lt
  rcases hcov with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · -- 第 1 行：$n=1$，$q=-1/8$，式 (8.2)
    refine ⟨1, by simp, ?_⟩
    have hq : (-1 / 8 : ℝ) ≤ Real.cos (((1 : ℕ) : ℝ) * θ) := by
      rw [Nat.cast_one, one_mul]
      linarith
    have hx0 : 0 < 9 * aN 1 - (-1 / 8) := by linarith [aN_ge_one 1]
    exact lt_of_le_of_lt (sSq_le_eight_two 1 hℓ0 hℓ1 hr0 hr1 hq)
      (eight_two_lt hx0 rows_one_to_three.1)
  · -- 第 2 行：$n=3$，$q=11/16$，式 (8.2)
    obtain ⟨ha, hb⟩ := h2
    refine ⟨3, by simp, ?_⟩
    have hq : (11 / 16 : ℝ) ≤ Real.cos (((3 : ℕ) : ℝ) * θ) := by
      rw [Nat.cast_ofNat, (cos_mul_eq_poly θ).2.2.1]
      exact block2_cos ha hb
    have hx0 : 0 < 9 * aN 3 - 11 / 16 := by linarith [aN_ge_one 3]
    exact lt_of_le_of_lt (sSq_le_eight_two 3 hℓ0 hℓ1 hr0 hr1 hq)
      (eight_two_lt hx0 rows_one_to_three.2.1)
  · -- 第 3 行：$n=2$，$q=7/25$，式 (8.2)
    refine ⟨2, by simp, ?_⟩
    have hq : (7 / 25 : ℝ) ≤ Real.cos (((2 : ℕ) : ℝ) * θ) := by
      rw [Nat.cast_ofNat, (cos_mul_eq_poly θ).2.1]
      exact block3_cos h3
    have hx0 : 0 < 9 * aN 2 - 7 / 25 := by linarith [aN_ge_one 2]
    exact lt_of_le_of_lt (sSq_le_eight_two 2 hℓ0 hℓ1 hr0 hr1 hq)
      (eight_two_lt hx0 rows_one_to_three.2.2)
  · -- 第 4 行：$n=3$，$q=1/3$，式 (8.3)，$v\in[-1,0]$
    obtain ⟨ha, hb, hv⟩ := h4
    refine ⟨3, by simp, ?_⟩
    have hq : (1 / 3 : ℝ) ≤ Real.cos (((3 : ℕ) : ℝ) * θ) := by
      rw [Nat.cast_ofNat, (cos_mul_eq_poly θ).2.2.1]
      exact (block4 ha hb hv).1
    have hsign : 0 ≤ Real.cos p * Real.sin (((3 : ℕ) : ℝ) * θ) := by
      rw [Nat.cast_ofNat, (sin_mul_eq_poly θ).2.2.1]
      exact sign_mul_sin_aux hsθ (block4 ha hb hv).2
    exact lt_of_le_of_lt (le_trans (sSq_le_eight_three 3 hℓ0 hℓ1 hr0 hr1 hp0 hp1 hq hsign)
      (eight_three_rhs_three hv0 hv1)) (lt_trans hC hE)
  · -- 第 5 行：$n=1$，$q=-1/4$，式 (8.3)，$v\in[0,3/4]$
    obtain ⟨ha, hb, hvA, hvB⟩ := h5
    refine ⟨1, by simp, ?_⟩
    have hq : (-1 / 4 : ℝ) ≤ Real.cos (((1 : ℕ) : ℝ) * θ) := by
      rw [Nat.cast_one, one_mul]
      have := (block5 hb hvA).1
      linarith
    have hsign : 0 ≤ Real.cos p * Real.sin (((1 : ℕ) : ℝ) * θ) := by
      rw [Nat.cast_one, (sin_mul_eq_poly θ).1, mul_one]
      exact mul_nonneg hvA hsθ
    exact lt_of_le_of_lt (le_trans (sSq_le_eight_three 1 hℓ0 hℓ1 hr0 hr1 hp0 hp1 hq hsign)
      (eight_three_rhs_one hvA hvB)) (lt_trans hA hE)
  · -- 第 6 行：$n=4$，$q=1/2$，式 (8.3)，$v\in[3/4,1]$
    obtain ⟨ha, hb, hvA⟩ := h6
    refine ⟨4, by simp, ?_⟩
    have hvA0 : 0 ≤ Real.cos p := by linarith
    have hq : (1 / 2 : ℝ) ≤ Real.cos (((4 : ℕ) : ℝ) * θ) := by
      rw [Nat.cast_ofNat, (cos_mul_eq_poly θ).2.2.2]
      exact (block6 ha hb hvA0).1
    have hsign : 0 ≤ Real.cos p * Real.sin (((4 : ℕ) : ℝ) * θ) := by
      rw [Nat.cast_ofNat, (sin_mul_eq_poly θ).2.2.2]
      exact sign_mul_sin_aux hsθ (block6 ha hb hvA0).2
    exact lt_of_le_of_lt (le_trans (sSq_le_eight_three 4 hℓ0 hℓ1 hr0 hr1 hp0 hp1 hq hsign)
      (eight_three_rhs_four hvA hv1)) (lt_trans hD hE)
  · -- 第 7 行：$n=2$，$q=-1/9$，式 (8.3)，$v\in[-1,0]$
    obtain ⟨ha, hb, hv⟩ := h7
    refine ⟨2, by simp, ?_⟩
    have hq : (-1 / 9 : ℝ) ≤ Real.cos (((2 : ℕ) : ℝ) * θ) := by
      rw [Nat.cast_ofNat, (cos_mul_eq_poly θ).2.1]
      exact (block7 ha hv).1
    have hsign : 0 ≤ Real.cos p * Real.sin (((2 : ℕ) : ℝ) * θ) := by
      rw [Nat.cast_ofNat, (sin_mul_eq_poly θ).2.1]
      exact sign_mul_sin_aux hsθ (block7 ha hv).2
    have hqa : (-1 / 9 : ℝ) ≤ aN 2 := by linarith [aN_ge_one 2]
    exact lt_of_le_of_lt (le_trans (sSq_le_eight_three 2 hℓ0 hℓ1 hr0 hr1 hp0 hp1 hq hsign)
      (eight_three_rhs_two le_rfl hqa hv0 hv1)) (lt_trans hB hE)
  · -- 第 8 行：$n=3$，$q=1/3$，式 (8.3)，$v\in[0,1]$
    obtain ⟨ha, hb, hv⟩ := h8
    refine ⟨3, by simp, ?_⟩
    have hq : (1 / 3 : ℝ) ≤ Real.cos (((3 : ℕ) : ℝ) * θ) := by
      rw [Nat.cast_ofNat, (cos_mul_eq_poly θ).2.2.1]
      exact (block8 ha hb hv).1
    have hsign : 0 ≤ Real.cos p * Real.sin (((3 : ℕ) : ℝ) * θ) := by
      rw [Nat.cast_ofNat, (sin_mul_eq_poly θ).2.2.1]
      exact sign_mul_sin_aux hsθ (block8 ha hb hv).2
    exact lt_of_le_of_lt (le_trans (sSq_le_eight_three 3 hℓ0 hℓ1 hr0 hr1 hp0 hp1 hq hsign)
      (eight_three_rhs_three hv0 hv1)) (lt_trans hC hE)

/-! ### 第 652 行：管面积函数 $h_1$ -/

/-- $k=33957/10000$（原稿第 652 行）。 -/
noncomputable def tubeK : ℝ := 33957 / 10000

/-- $h_1(r)=k\tanh r/\cosh(2r)$（原稿第 652 行）。 -/
noncomputable def tubeH1 (r : ℝ) : ℝ := tubeK * Real.tanh r / Real.cosh (2 * r)

private lemma tubeK_pos : 0 < tubeK := by unfold tubeK; norm_num

/-- $h_1$ 的导数：$k(\cosh 2r-\sinh^2 2r)/(\cosh r\cosh 2r)^2$（商法则计算；原稿第 652 行没有给出导数，此处为常规补全）。 -/
private lemma hasDerivAt_tubeH1 (r : ℝ) :
    HasDerivAt tubeH1
      (tubeK * (Real.cosh (2 * r) - Real.sinh (2 * r) ^ 2) / (Real.cosh r * Real.cosh (2 * r)) ^ 2) r := by
  have hc0 : 0 < Real.cosh r := Real.cosh_pos r
  have hc2pos : 0 < Real.cosh (2 * r) := Real.cosh_pos _
  have hfun : tubeH1 = fun t : ℝ => tubeK * Real.sinh t / (Real.cosh t * Real.cosh (2 * t)) := by
    funext t
    unfold tubeH1
    rw [Real.tanh_eq_sinh_div_cosh]
    have := (Real.cosh_pos t).ne'
    field_simp
  rw [hfun]
  have hs : HasDerivAt Real.sinh (Real.cosh r) r := Real.hasDerivAt_sinh r
  have hc : HasDerivAt Real.cosh (Real.sinh r) r := Real.hasDerivAt_cosh r
  have hc2 : HasDerivAt (fun t : ℝ => Real.cosh (2 * t)) (Real.sinh (2 * r) * (2 * 1)) r :=
    ((hasDerivAt_id' r).const_mul 2).cosh
  have hnum : HasDerivAt (fun t : ℝ => tubeK * Real.sinh t) (tubeK * Real.cosh r) r :=
    hs.const_mul tubeK
  have hden : HasDerivAt (fun t : ℝ => Real.cosh t * Real.cosh (2 * t))
      (Real.sinh r * Real.cosh (2 * r) + Real.cosh r * (Real.sinh (2 * r) * (2 * 1))) r :=
    hc.mul hc2
  have hne : Real.cosh r * Real.cosh (2 * r) ≠ 0 := (mul_pos hc0 hc2pos).ne'
  have hq : HasDerivAt (fun t : ℝ => tubeK * Real.sinh t / (Real.cosh t * Real.cosh (2 * t)))
      ((tubeK * Real.cosh r * (Real.cosh r * Real.cosh (2 * r))
        - tubeK * Real.sinh r * (Real.sinh r * Real.cosh (2 * r)
          + Real.cosh r * (Real.sinh (2 * r) * (2 * 1)))) / (Real.cosh r * Real.cosh (2 * r)) ^ 2) r :=
    HasDerivAt.div hnum hden hne
  refine hq.congr_deriv ?_
  congr 1
  linear_combination (tubeK * Real.cosh (2 * r)) * Real.cosh_sq r
    + (tubeK * Real.sinh (2 * r)) * Real.sinh_two_mul r

/-- 恒等式 $\cosh 2r-\sinh^2 2r=1-2\sinh^2 r-4\sinh^4 r$。 -/
private lemma cosh_two_sub_sinh_two_sq (r : ℝ) :
    Real.cosh (2 * r) - Real.sinh (2 * r) ^ 2
      = 1 - 2 * Real.sinh r ^ 2 - 4 * Real.sinh r ^ 4 := by
  rw [Real.cosh_two_mul, Real.sinh_two_mul]
  linear_combination (1 - 4 * Real.sinh r ^ 2) * Real.cosh_sq r

/-- 「$h_1$ 在正半轴仅有唯一内极大点」：存在 $r^*>0$，$h_1$ 在 $[0,r^*]$ 上严格增、在 $[r^*,\infty)$ 上严格减。 -/
theorem tubeH1_unimodal :
    ∃ rs : ℝ, 0 < rs ∧ StrictMonoOn tubeH1 (Set.Icc 0 rs) ∧ StrictAntiOn tubeH1 (Set.Ici rs) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : 1 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  obtain ⟨s0, hs0def⟩ : ∃ s0 : ℝ, s0 = (Real.sqrt 5 - 1) / 4 := ⟨_, rfl⟩
  have hs0 : 4 * s0 ^ 2 + 2 * s0 - 1 = 0 := by
    rw [hs0def]
    linear_combination (1 / 4 : ℝ) * h5
  have hs0pos : 0 < s0 := by rw [hs0def]; linarith
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = Real.sqrt s0 := ⟨_, rfl⟩
  have hσpos : 0 < σ := by rw [hσdef]; exact Real.sqrt_pos.mpr hs0pos
  have hσsq : σ ^ 2 = s0 := by rw [hσdef]; exact Real.sq_sqrt hs0pos.le
  obtain ⟨rs, hrsdef⟩ : ∃ rs : ℝ, rs = Real.arsinh σ := ⟨_, rfl⟩
  have hsinh_rs : Real.sinh rs = σ := by rw [hrsdef]; exact Real.sinh_arsinh σ
  have hrs_pos : 0 < rs := by rw [hrsdef]; exact Real.arsinh_pos_iff.mpr hσpos
  have hderiv : ∀ x : ℝ, deriv tubeH1 x
      = tubeK * (1 - 2 * Real.sinh x ^ 2 - 4 * Real.sinh x ^ 4)
        / (Real.cosh x * Real.cosh (2 * x)) ^ 2 := by
    intro x
    rw [(hasDerivAt_tubeH1 x).deriv, cosh_two_sub_sinh_two_sq]
  refine ⟨rs, hrs_pos, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc 0 rs)
    · exact fun x _ => (hasDerivAt_tubeH1 x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [hderiv x]
      have hsx : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx.1
      have hsx' : Real.sinh x < σ := by
        rw [← hsinh_rs]
        exact Real.sinh_lt_sinh.mpr hx.2
      have hu : Real.sinh x ^ 2 < s0 := by nlinarith
      have hN : 0 < 1 - 2 * Real.sinh x ^ 2 - 4 * Real.sinh x ^ 4 := by
        nlinarith [mul_pos (sub_pos.2 hu)
          (show (0 : ℝ) < 2 + 4 * Real.sinh x ^ 2 + 4 * s0 by nlinarith [sq_nonneg (Real.sinh x)])]
      apply div_pos (mul_pos tubeK_pos hN)
      exact pow_pos (mul_pos (Real.cosh_pos x) (Real.cosh_pos _)) 2
  · apply strictAntiOn_of_deriv_neg (convex_Ici rs)
    · exact fun x _ => (hasDerivAt_tubeH1 x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [hderiv x]
      have hsx : σ < Real.sinh x := by
        rw [← hsinh_rs]
        exact Real.sinh_lt_sinh.mpr hx
      have hu : s0 < Real.sinh x ^ 2 := by nlinarith
      have hN : 1 - 2 * Real.sinh x ^ 2 - 4 * Real.sinh x ^ 4 < 0 := by
        nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 hu)
          (show (0 : ℝ) < 2 + 4 * Real.sinh x ^ 2 + 4 * s0 by nlinarith [sq_nonneg (Real.sinh x)])]
      apply div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg tubeK_pos hN)
      exact pow_pos (mul_pos (Real.cosh_pos x) (Real.cosh_pos _)) 2

/-- 「$h_1(r_0)=4k/15$、$h_1(r_1)=3k/10$」。 -/
theorem tubeH1_values : tubeH1 tubeR0 = 4 * tubeK / 15 ∧ tubeH1 tubeR1 = 3 * tubeK / 10 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hsh, hch⟩ := sinh_cosh_tubeR0
  have htanh0 : Real.tanh tubeR0 = 1 / 3 := by
    have hs2ne : Real.sqrt 2 ≠ 0 := by positivity
    rw [Real.tanh_eq_sinh_div_cosh, hsh, hch]
    field_simp
  have hcosh0 : Real.cosh (2 * tubeR0) = 5 / 4 := by
    rw [Real.cosh_two_mul, hsh, hch]
    linear_combination (5 / 8 : ℝ) * hs2
  constructor
  · unfold tubeH1
    rw [htanh0, hcosh0]
    ring
  · have htanh1 : Real.tanh tubeR1 = 1 / 2 := Real.tanh_artanh ⟨by norm_num, by norm_num⟩
    have hC := Real.cosh_pos tubeR1
    have hSC : Real.sinh tubeR1 = 1 / 2 * Real.cosh tubeR1 := by
      have h := Real.tanh_eq_sinh_div_cosh tubeR1
      rw [htanh1, eq_div_iff hC.ne'] at h
      linarith
    have hcs := Real.cosh_sq tubeR1
    rw [hSC] at hcs
    have hC2 : Real.cosh tubeR1 ^ 2 = 4 / 3 := by
      linear_combination (4 / 3 : ℝ) * hcs
    have hS2 : Real.sinh tubeR1 ^ 2 = 1 / 3 := by
      rw [hSC]
      linear_combination (1 / 4 : ℝ) * hC2
    have hcosh2 : Real.cosh (2 * tubeR1) = 5 / 3 := by
      rw [Real.cosh_two_mul, hC2, hS2]
      norm_num
    unfold tubeH1
    rw [htanh1, hcosh2]
    ring

/-- $\operatorname{artanh}$ 在 $(-1,1)$ 上的导数 $1/(1-x^2)$（由 $\operatorname{artanh}x=\frac12\log\frac{1+x}{1-x}$ 得）。 -/
private lemma hasDerivAt_artanh_aux {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    HasDerivAt Real.artanh (1 / (1 - x ^ 2)) x := by
  have hmem : ∀ᶠ y in nhds x, y ∈ Set.Ioo (-1 : ℝ) 1 := Ioo_mem_nhds hx1 hx2
  have hfeq : Real.artanh =ᶠ[nhds x] fun y => 1 / 2 * Real.log ((1 + y) / (1 - y)) := by
    filter_upwards [hmem] with y hy
    exact Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩
  have h1m : (1 - x) ≠ 0 := (show (0 : ℝ) < 1 - x by linarith).ne'
  have h1p : (1 + x) ≠ 0 := (show (0 : ℝ) < 1 + x by linarith).ne'
  have hn : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
  have hd : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
  have hq : HasDerivAt (fun y : ℝ => (1 + y) / (1 - y))
      ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x := HasDerivAt.div hn hd h1m
  have hlog := HasDerivAt.log hq (div_ne_zero h1p h1m)
  have hfin : HasDerivAt (fun y : ℝ => 1 / 2 * Real.log ((1 + y) / (1 - y))) (1 / (1 - x ^ 2)) x := by
    have h1x2 : (1 - x ^ 2) ≠ 0 := (show (0 : ℝ) < 1 - x ^ 2 by nlinarith).ne'
    refine (hlog.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    field_simp
    ring
  exact hfin.congr_of_eventuallyEq hfeq

/-- 在 $[0,1)$ 上，导数处处为正的函数严格递增。 -/
private lemma strictMonoOn_Ico_of_hasDerivAt {F F' : ℝ → ℝ}
    (hF : ∀ y : ℝ, -1 < y → y < 1 → HasDerivAt F (F' y) y)
    (hpos : ∀ y : ℝ, 0 < y → y < 1 → 0 < F' y) : StrictMonoOn F (Set.Ico 0 1) := by
  have hint : interior (Set.Ico (0 : ℝ) 1) = Set.Ioo 0 1 := interior_Ico
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := F') (convex_Ico 0 1) ?_ ?_ ?_
  · intro y hy
    exact (hF y (by linarith [hy.1]) hy.2).continuousAt.continuousWithinAt
  · intro y hy
    rw [hint] at hy
    exact (hF y (by linarith [hy.1]) hy.2).hasDerivWithinAt
  · intro y hy
    rw [hint] at hy
    exact hpos y hy.1 hy.2

/-- 严格形式：$0<x<1$ 时 $\operatorname{artanh}x<x+x^3/[3(1-x^2)]$。 -/
private lemma artanh_lt_add_cube_strict {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    Real.artanh x < x + x ^ 3 / (3 * (1 - x ^ 2)) := by
  set F : ℝ → ℝ := fun y => y + y ^ 3 / (3 * (1 - y ^ 2)) - Real.artanh y with hFdef
  have hF : ∀ y : ℝ, -1 < y → y < 1 →
      HasDerivAt F (2 * y ^ 4 / (3 * (1 - y ^ 2) ^ 2)) y := by
    intro y hy1 hy2
    have hpos : (0 : ℝ) < 1 - y ^ 2 := by nlinarith
    have hne : 3 * (1 - y ^ 2) ≠ 0 := by positivity
    have hc : HasDerivAt (fun t : ℝ => t ^ 3) (3 * y ^ 2) y := by
      simpa using hasDerivAt_pow 3 y
    have hd : HasDerivAt (fun t : ℝ => 3 * (1 - t ^ 2)) (-(6 * y)) y := by
      have h := ((hasDerivAt_pow 2 y).const_sub 1).const_mul (3 : ℝ)
      convert h using 1
      norm_num
      ring
    have hfrac := hc.div hd hne
    have hart := hasDerivAt_artanh_aux hy1 hy2
    have hsum := ((hasDerivAt_id y).add hfrac).sub hart
    refine (hsum.congr_deriv ?_)
    field_simp
    ring
  have hpos : ∀ y : ℝ, 0 < y → y < 1 → 0 < 2 * y ^ 4 / (3 * (1 - y ^ 2) ^ 2) := by
    intro y hy0 hy1
    have : (0 : ℝ) < 1 - y ^ 2 := by nlinarith
    positivity
  have hmono := strictMonoOn_Ico_of_hasDerivAt hF hpos
  have h := hmono (Set.left_mem_Ico.2 zero_lt_one) ⟨h0.le, h1⟩ h0
  simp only [hFdef, Real.artanh_zero] at h
  norm_num at h
  linarith

/-- $\operatorname{artanh}x\le x+x^3/[3(1-x^2)]$（$0\le x<1$；原稿第 682 行）。第 652 行的严格不等号由严格版 `artanh_lt_add_cube_strict` 给出（见 `log_four_thirds_lt`）。 -/
theorem artanh_le_add_cube {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Real.artanh x ≤ x + x ^ 3 / (3 * (1 - x ^ 2)) := by
  rcases eq_or_lt_of_le h0 with h | h
  · subst h
    simp
  · exact (artanh_lt_add_cube_strict h h1).le

/-- 「$\log(4/3)=2\operatorname{artanh}(1/7)<2(1/7+1/1008)$」。 -/
theorem log_four_thirds_lt :
    Real.log (4 / 3) = 2 * Real.artanh (1 / 7) ∧ 2 * Real.artanh (1 / 7) < 2 * (1 / 7 + 1 / 1008) := by
  have h1 : Real.artanh (1 / 7) = 1 / 2 * Real.log ((1 + 1 / 7) / (1 - 1 / 7)) :=
    Real.artanh_eq_half_log ⟨by norm_num, by norm_num⟩
  have e : (1 + 1 / 7 : ℝ) / (1 - 1 / 7) = 4 / 3 := by norm_num
  rw [e] at h1
  refine ⟨by rw [h1]; ring, ?_⟩
  have h2 := artanh_lt_add_cube_strict (x := 1 / 7) (by norm_num) (by norm_num)
  have e2 : (1 / 7 : ℝ) + (1 / 7) ^ 3 / (3 * (1 - (1 / 7) ^ 2)) = 1 / 7 + 1 / 1008 := by norm_num
  rw [e2] at h2
  linarith

/-- 下界：$0\le x<1$ 时 $x+x^3/3+x^5/5\le\operatorname{artanh}x$。 -/
private lemma add_cube_fifth_le_artanh {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    x + x ^ 3 / 3 + x ^ 5 / 5 ≤ Real.artanh x := by
  set G : ℝ → ℝ := fun y => Real.artanh y - y - y ^ 3 / 3 - y ^ 5 / 5 with hGdef
  have hG : ∀ y : ℝ, -1 < y → y < 1 → HasDerivAt G (y ^ 6 / (1 - y ^ 2)) y := by
    intro y hy1 hy2
    have hpos : (0 : ℝ) < 1 - y ^ 2 := by nlinarith
    have hc3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (y ^ 2) y := by
      have h := ((hasDerivAt_pow 3 y).div_const 3)
      convert h using 1
      norm_num
    have hc5 : HasDerivAt (fun t : ℝ => t ^ 5 / 5) (y ^ 4) y := by
      have h := ((hasDerivAt_pow 5 y).div_const 5)
      convert h using 1
      norm_num
    have hsum := ((((hasDerivAt_artanh_aux hy1 hy2).sub (hasDerivAt_id' y)).sub hc3).sub hc5)
    refine hsum.congr_deriv ?_
    have hne : (1 - y ^ 2) ≠ 0 := hpos.ne'
    field_simp
    ring
  have hpos : ∀ y : ℝ, 0 < y → y < 1 → 0 < y ^ 6 / (1 - y ^ 2) := by
    intro y hy0 hy1
    have : (0 : ℝ) < 1 - y ^ 2 := by nlinarith
    positivity
  have hmono := strictMonoOn_Ico_of_hasDerivAt hG hpos
  rcases eq_or_lt_of_le h0 with h | h
  · subst h
    norm_num
  · have h2 := hmono (Set.left_mem_Ico.2 zero_lt_one) ⟨h0, h1⟩ h
    simp only [hGdef, Real.artanh_zero] at h2
    linarith

/-- 「与 $\pi<22/7$ 知二者均大于 $\pi\log(4/3)=2\pi L$」。 -/
theorem tubeH1_values_gt :
    π * Real.log (4 / 3) = 2 * π * lenL ∧ 2 * π * lenL < 4 * tubeK / 15 ∧ 2 * π * lenL < 3 * tubeK / 10 := by
  have e : 2 * π * lenL = π * Real.log (4 / 3) := by unfold lenL; ring
  have hpi22 : π < 22 / 7 := by
    have := Real.pi_lt_d4
    norm_num at this ⊢
    linarith
  have hlog : Real.log (4 / 3) < 2 * (1 / 7 + 1 / 1008) := by
    rw [log_four_thirds_lt.1]
    exact log_four_thirds_lt.2
  have hLpos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hmain : π * Real.log (4 / 3) < 22 / 7 * (2 * (1 / 7 + 1 / 1008)) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hpi22 hLpos)
      (le_of_lt (mul_lt_mul_of_pos_left hlog (by norm_num : (0 : ℝ) < 22 / 7)))
  refine ⟨e.symm, ?_, ?_⟩
  · rw [e]
    unfold tubeK
    norm_num at hmain ⊢
    linarith
  · rw [e]
    unfold tubeK
    norm_num at hmain ⊢
    linarith

/-- 「因区间 $[r_0,r_1]$ 上无内极小点，$h_1$ 在其上恒大于 $2\pi L$」。 -/
theorem tubeH1_gt_on {r : ℝ} (h0 : tubeR0 ≤ r) (h1 : r ≤ tubeR1) : 2 * π * lenL < tubeH1 r := by
  obtain ⟨rs, _, hmono, hanti⟩ := tubeH1_unimodal
  obtain ⟨hv0, hv1⟩ := tubeH1_values
  obtain ⟨_, hg0, hg1⟩ := tubeH1_values_gt
  have hr0 : 0 ≤ tubeR0 := by
    unfold tubeR0
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  rcases le_total r rs with hr | hr
  · have hle : tubeH1 tubeR0 ≤ tubeH1 r :=
      hmono.monotoneOn ⟨hr0, h0.trans hr⟩ ⟨hr0.trans h0, hr⟩ h0
    linarith
  · have hle : tubeH1 tubeR1 ≤ tubeH1 r :=
      hanti.antitoneOn (show rs ≤ r from hr) (show rs ≤ tubeR1 from hr.trans h1) h1
    linarith

/-- 「结合 $R\ge r_0$ 必有 $R>r_1$」（原稿第 652 行）：管面积定理给出 $2\pi\ell\ge h_1(R)$（文献 [8]，阶段 4 接入，这里作前提）。 -/
theorem tube_radius_gt_r1 {R ℓ : ℝ} (hR : tubeR0 ≤ R) (hℓ : ℓ ≤ lenL) (harea : tubeH1 R ≤ 2 * π * ℓ) :
    tubeR1 < R := by
  by_contra h
  have hR1 : R ≤ tubeR1 := not_lt.mp h
  have hgt : 2 * π * lenL < tubeH1 R := tubeH1_gt_on hR hR1
  have hmul : 2 * π * ℓ ≤ 2 * π * lenL := mul_le_mul_of_nonneg_left hℓ (by positivity)
  linarith

/-- $r_0<r_1$（区间 $[r_0,r_1]$ 非空；见证）。 -/
theorem tubeR0_lt_tubeR1 : tubeR0 < tubeR1 := by
  have e : Real.artanh (1 / 2) = 1 / 2 * Real.log 3 := by
    rw [Real.artanh_eq_half_log ⟨by norm_num, by norm_num⟩]
    norm_num
  unfold tubeR0 tubeR1
  rw [e]
  have := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
  linarith

/-! ### 第 654 至 658 行附注的数值 -/

/-- 「由 $\cosh(4/25)\le[1-(4/25)^2/2]^{-1}<71/70$」。 -/
theorem cosh_four_twentyfifths_lt :
    Real.cosh (4 / 25) ≤ (1 - (4 / 25) ^ 2 / 2)⁻¹ ∧ (1 - (4 / 25 : ℝ) ^ 2 / 2)⁻¹ < 71 / 70 := by
  have h1 : Real.cosh (4 / 25) ≤ Real.exp ((4 / 25 : ℝ) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
  have hy1 : (0 : ℝ) < 1 - (4 / 25 : ℝ) ^ 2 / 2 := by norm_num
  have hexp := Real.add_one_le_exp (-((4 / 25 : ℝ) ^ 2 / 2))
  rw [Real.exp_neg] at hexp
  have hp := Real.exp_pos ((4 / 25 : ℝ) ^ 2 / 2)
  have hmul : Real.exp ((4 / 25 : ℝ) ^ 2 / 2) * (1 - (4 / 25 : ℝ) ^ 2 / 2) ≤ 1 := by
    have h2 := mul_le_mul_of_nonneg_left hexp hp.le
    rw [mul_inv_cancel₀ hp.ne'] at h2
    linarith
  have hE : Real.exp ((4 / 25 : ℝ) ^ 2 / 2) ≤ (1 - (4 / 25 : ℝ) ^ 2 / 2)⁻¹ := by
    rw [← one_div, le_div_iff₀ hy1]
    exact hmul
  exact ⟨h1.trans hE, by norm_num⟩

/-- 「$\left(1+\frac{71}{70}\right)\frac{10000}{7599}-1<\frac53=\cosh(\log 3)$」；$\frac{10000}{7599}=\cosh^2(\operatorname{artanh}\frac{49}{100})$。 -/
theorem remark_bound :
    Real.cosh (Real.artanh (49 / 100)) ^ 2 = 10000 / 7599 ∧
    (1 + 71 / 70 : ℝ) * (10000 / 7599) - 1 < 5 / 3 ∧ Real.cosh (Real.log 3) = 5 / 3 := by
  refine ⟨?_, by norm_num, ?_⟩
  · rw [Real.cosh_artanh ⟨by norm_num, by norm_num⟩, div_pow, one_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num

/-- 「故最大管半径至少为 $\operatorname{artanh}(49/100)>0.531$」。 -/
theorem artanh_forty_nine_hundredths_gt : (531 / 1000 : ℝ) < Real.artanh (49 / 100) := by
  have h := add_cube_fifth_le_artanh (x := 49 / 100) (by norm_num) (by norm_num)
  norm_num at h
  linarith

/-- 见证：`exists_sSq_lt` 的前提可满足（$\ell=r=\theta=p=0$）。 -/
theorem exists_sSq_lt_witness :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ lenL ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ tubeR0 ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ π ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ π := by
  have hpi := Real.pi_pos
  refine ⟨le_rfl, ?_, le_rfl, ?_, le_rfl, hpi.le, le_rfl, hpi.le⟩
  · unfold lenL
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4 / 3)
    linarith
  · unfold tubeR0
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    linarith

/-- 见证：`tube_radius_gt_r1` 的前提可满足（取 $R=2$、$\ell=L$，需证 $h_1(2)\le2\pi L$）。
$h_1(2)\le k/\cosh 4\le k/5<3/4\le\pi/4\le\pi\log(4/3)=2\pi L$，其中 $k=33957/10000$。 -/
theorem tube_radius_gt_r1_witness :
    tubeR0 ≤ 2 ∧ lenL ≤ lenL ∧ tubeH1 2 ≤ 2 * π * lenL := by
  refine ⟨?_, le_rfl, ?_⟩
  · unfold tubeR0
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  · have hc : (5 : ℝ) ≤ Real.cosh 4 := by
      rw [Real.cosh_eq]
      have h4 : (13 : ℝ) ≤ Real.exp 4 := by
        have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        norm_num at this ⊢
        linarith
      have hpos : 0 < Real.exp (-4) := Real.exp_pos _
      linarith
    have ht : Real.tanh 2 ≤ 1 := (Real.tanh_lt_one 2).le
    have hk : tubeH1 2 ≤ tubeK / 5 := by
      unfold tubeH1
      have e4 : (2 : ℝ) * 2 = 4 := by norm_num
      rw [e4]
      have hpos : 0 < Real.cosh 4 := by linarith
      rw [div_le_iff₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_left ht tubeK_pos.le,
        mul_le_mul_of_nonneg_left hc tubeK_pos.le]
    have hL : 1 / 4 ≤ Real.log (4 / 3) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      norm_num at this ⊢
      linarith
    have hK : tubeK / 5 ≤ 3 / 4 := by unfold tubeK; norm_num
    have h2 : 2 * π * lenL = π * Real.log (4 / 3) := by unfold lenL; ring
    have hpi3 : 3 ≤ π := Real.pi_gt_three.le
    have hmul := mul_le_mul_of_nonneg_left hL (Real.pi_pos.le)
    rw [h2]
    linarith

end LinearVolumeBound
