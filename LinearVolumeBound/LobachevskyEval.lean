module

public import LinearVolumeBound.Lobachevsky
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Λ 的高精度求值（第 5 至 7 节数值表的基础设施）

第 5 节的表要 $\Lambda$ 在 $(0,\pi)$ 内、包括大于 $1$ 的自变量处、精度约 $10^{-6}$ 的值：
例如第 390 行 $G(0.830,1.728)<4.13060$，真值约 $4.1305707$，余量约 $2.9\times10^{-5}$，
而 $G$ 含 $3+2+6=11$ 份 $\Lambda$。第 7 节第 561 行说其中的 $\Lambda$ 值「由标准级数展开并配以余项界求得」，
没有说是哪一个级数；第 5 节没有说怎样求值。这里用的是 Clausen 函数在 $0$ 附近的展开

$$\Lambda(\theta)=\theta-\theta\log(2\theta)+\sum_{k\ge1}c_k\,\theta^{2k+1},\qquad
c_k=\frac{\lvert B_{2k}\rvert\,2^{2k}}{2k\,(2k+1)!}=\frac{\zeta(2k)}{k(2k+1)\pi^{2k}},\qquad 0<\theta<\pi,$$

$B_{2k}$ 是 Bernoulli 数。各项为正，所以部分和是下界；$\zeta(2k)\le\pi^2/6$ 给出几何型的上界余项。
在 $(0,\pi/2]$ 上公比至多 $1/4$，再用 $\Lambda(\pi-\theta)=-\Lambda(\theta)$（见 `LinearVolumeBound/Proposition41.lean` 的 `lobachevsky_pi_sub_neg`；本文件不导入该模块）把 $(\pi/2,\pi)$ 的自变量折回来。

这是原稿没有给出的求值方法（第 5 节的表、第 7 节第 561 行），属于为继续检查而补的做法。
证明已完成：$\log(\sin\theta/\theta)=-\sum_k\zeta(2k)\theta^{2k}/(k\pi^{2k})$ 由 Euler 正弦乘积
（`Real.tendsto_euler_sin_prod`，见 `s5a_hasSum_neg_log_euler_factor`）得出，$\zeta(2k)$ 经 `hasSum_zeta_nat` 的 Bernoulli 公式化为 $c_k$（`s5a_hasSum_zeta_lobCoeff`）。
展开式 `hasSum_lobachevsky_bernoulli` 与余项界都已证毕。

## Lean 的约定值

`Real.log 0 = 0`：$\theta=0$ 时 `lobMain 0 = 0`，与 $\theta\log(2\theta)\to0$ 的极限一致；下面的陈述都要求 $\theta>0$，
不依赖这条约定。`bernoulli` 取 $B_1=-1/2$ 的约定，与这里只用到的偶数下标无关。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset

/-- 展开式的系数 $c_k=\lvert B_{2k}\rvert\,2^{2k}/(2k\,(2k+1)!)$，$k\ge1$（$k=0$ 时分母为 $0$，按约定取 $0$，展开式不用它）。 -/
noncomputable def lobCoeff (k : ℕ) : ℝ :=
  |((bernoulli (2 * k) : ℚ) : ℝ)| * 2 ^ (2 * k) / (2 * k * ((2 * k + 1).factorial : ℝ))

/-- 展开式的非多项式部分 $\theta-\theta\log(2\theta)$。 -/
noncomputable def lobMain (θ : ℝ) : ℝ :=
  θ - θ * Real.log (2 * θ)

/-- 截到第 $n$ 项的部分和 $\theta-\theta\log(2\theta)+\sum_{k=1}^n c_k\theta^{2k+1}$。 -/
noncomputable def lobPartial (n : ℕ) (θ : ℝ) : ℝ :=
  lobMain θ + ∑ k ∈ Finset.Icc 1 n, lobCoeff k * θ ^ (2 * k + 1)

/-! ### 系数的锚点 -/

/-- 锚点：$c_1=\lvert B_2\rvert\cdot4/(2\cdot3!)=1/18$，即 $\zeta(2)/(3\pi^2)$。 -/
theorem lobCoeff_one : lobCoeff 1 = 1 / 18 := by
  rw [lobCoeff, bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_two]
  norm_num [Nat.factorial]

/-- 锚点：$c_2=\lvert B_4\rvert\cdot16/(4\cdot5!)=1/900$，即 $\zeta(4)/(10\pi^4)$。$B_4<0$，所以这条也钉住绝对值。 -/
theorem lobCoeff_two : lobCoeff 2 = 1 / 900 := by
  rw [lobCoeff, bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  norm_num [Nat.factorial]

/-! ### 辅助：系数与 $\zeta(2k)$

以下 `s5a_` 引理服务于展开式与余项界。 -/

theorem s5a_lobCoeff_nonneg (k : ℕ) : 0 ≤ lobCoeff k := by
  unfold lobCoeff
  positivity

/-- $\zeta(2k)=k(2k+1)\pi^{2k}c_k$，$k\ge1$。由 `hasSum_zeta_nat` 的 Bernoulli 公式，
$\zeta(2k)>0$ 定出 $B_{2k}$ 的符号，所以绝对值可以去掉。 -/
theorem s5a_hasSum_zeta_lobCoeff {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ (2 * k))
      ((k : ℝ) * (2 * k + 1) * π ^ (2 * k) * lobCoeff k) := by
  have h := hasSum_zeta_nat hk
  convert h using 1
  have hpos : 0 < (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * π ^ (2 * k) *
      ((bernoulli (2 * k) : ℚ) : ℝ) / ((2 * k).factorial : ℝ) := by
    have h1 := le_hasSum h 1 (fun j _ => by positivity)
    simp only [Nat.cast_one, one_pow, div_one] at h1
    linarith
  set B : ℝ := ((bernoulli (2 * k) : ℚ) : ℝ) with hB
  have hsB : 0 < (-1 : ℝ) ^ (k + 1) * B := by
    have h2 : 0 < (2 : ℝ) ^ (2 * k - 1) * π ^ (2 * k) / ((2 * k).factorial : ℝ) := by positivity
    have h3 : (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * π ^ (2 * k) * B /
        ((2 * k).factorial : ℝ) =
        ((-1 : ℝ) ^ (k + 1) * B) * ((2 : ℝ) ^ (2 * k - 1) * π ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
      ring
    rw [h3] at hpos
    exact pos_of_mul_pos_left hpos h2.le
  have habs : |B| = (-1 : ℝ) ^ (k + 1) * B := by
    rw [← abs_of_pos hsB, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  unfold lobCoeff
  rw [← hB, habs]
  have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have e2 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by ring
  have e3 : 2 * (m + 1) = 2 * m + 2 := by ring
  rw [e1, e2, Nat.factorial_succ, e3]
  push_cast
  field_simp
  ring

/-- $c_k\pi^{2k}\le\zeta(2)/(k(2k+1))$，$k\ge1$：由 $\zeta(2k)\le\zeta(2)=\pi^2/6$。 -/
theorem s5a_lobCoeff_mul_pi_pow_le {k : ℕ} (hk : k ≠ 0) :
    lobCoeff k * π ^ (2 * k) ≤ π ^ 2 / 6 / ((k : ℝ) * (2 * k + 1)) := by
  have hle := hasSum_le (fun n : ℕ => ?_) (s5a_hasSum_zeta_lobCoeff hk) hasSum_zeta_two
  · have hpos : 0 < (k : ℝ) * (2 * k + 1) := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
      positivity
    rw [le_div_iff₀ hpos]
    linarith
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hk]
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      apply one_div_le_one_div_of_le (by positivity)
      calc (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * 1 := by ring
        _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * k - 2) := by
            gcongr; exact one_le_pow₀ h1
        _ = (n : ℝ) ^ (2 * k) := by
            rw [← pow_add]; congr 1; omega

/-! ### 辅助：$\log(\theta/\sin\theta)$ 的幂级数

Euler 正弦乘积取对数得 $\log(\pi x)-\log\sin(\pi x)=-\sum_j\log(1-x^2/(j+1)^2)$，
每个对数展开成 $\sum_k y^{k+1}/(k+1)$，交换二重和（各项非负），内层和是 $\zeta(2k+2)$。 -/

/-- 本模块内部：$0<x<1$ 时 $0<1-x^2/(j+1)^2\le1$。 -/
private theorem s5a_euler_factor_mem {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (j : ℕ) :
    0 < x ^ 2 / ((j : ℝ) + 1) ^ 2 ∧ x ^ 2 / ((j : ℝ) + 1) ^ 2 < 1 := by
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by have := j.cast_nonneg (α := ℝ); linarith
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  nlinarith

/-- Euler 正弦乘积取对数：$0<x<1$ 时
$\sum_j-\log(1-x^2/(j+1)^2)=\log(\pi x)-\log\sin(\pi x)$。 -/
theorem s5a_hasSum_neg_log_euler_factor {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasSum (fun j : ℕ => -Real.log (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2))
      (Real.log (π * x) - Real.log (Real.sin (π * x))) := by
  have hfac := s5a_euler_factor_mem h0 h1
  have hnonneg : ∀ j : ℕ, 0 ≤ -Real.log (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2) := fun j =>
    neg_nonneg.2 (Real.log_nonpos (by linarith [(hfac j).2]) (by linarith [(hfac j).1]))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hπx : 0 < π * x := mul_pos pi_pos h0
  have hsin : 0 < Real.sin (π * x) :=
    Real.sin_pos_of_pos_of_lt_pi hπx (by nlinarith [pi_pos])
  have hlog := ((Real.continuousAt_log hsin.ne').tendsto).comp (Real.tendsto_euler_sin_prod x)
  have heq : ∀ n : ℕ, ∑ j ∈ Finset.range n, -Real.log (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2) =
      Real.log (π * x) - Real.log (π * x * ∏ j ∈ Finset.range n,
        ((1 : ℝ) - x ^ 2 / ((j : ℝ) + 1) ^ 2)) := by
    intro n
    have hne : ∀ j ∈ Finset.range n, (1 : ℝ) - x ^ 2 / ((j : ℝ) + 1) ^ 2 ≠ 0 :=
      fun j _ => by linarith [(hfac j).2]
    rw [Real.log_mul hπx.ne' (Finset.prod_ne_zero_iff.2 hne), Real.log_prod hne,
      Finset.sum_neg_distrib]
    ring
  simp_rw [heq]
  exact tendsto_const_nhds.sub hlog

/-- $\zeta(2k+2)$ 写成从 $j=0$ 起的 $\sum_j 1/(j+1)^{2k+2}$。 -/
private theorem s5a_hasSum_zeta_shift (k : ℕ) :
    HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ (2 * (k + 1)))
      (((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * π ^ (2 * (k + 1)) * lobCoeff (k + 1)) := by
  have h := (hasSum_nat_add_iff' 1).2 (s5a_hasSum_zeta_lobCoeff (Nat.succ_ne_zero k))
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Nat.cast_add, Nat.cast_one] at h
  simpa using h

/-- 二重和交换：$0<x<1$ 时 $\sum_k\frac{x^{2k+2}}{k+1}\zeta(2k+2)=\log(\pi x)-\log\sin(\pi x)$，
其中 $\zeta(2k+2)$ 写成 $(k+1)(2k+3)\pi^{2k+2}c_{k+1}$。 -/
theorem s5a_hasSum_log_div_sin_pi_mul {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasSum (fun k : ℕ => x ^ (2 * (k + 1)) / ((k : ℝ) + 1) *
        (((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * π ^ (2 * (k + 1)) * lobCoeff (k + 1)))
      (Real.log (π * x) - Real.log (Real.sin (π * x))) := by
  have hfac := s5a_euler_factor_mem h0 h1
  set a : ℕ × ℕ → ℝ := fun p => (x ^ 2 / ((p.1 : ℝ) + 1) ^ 2) ^ (p.2 + 1) / ((p.2 : ℝ) + 1) with ha
  have ha0 : 0 ≤ a := fun p => by
    have := (hfac p.1).1
    simp only [ha, Pi.zero_apply]
    positivity
  -- 固定 j，对 k 求和是 -log(1 - x²/(j+1)²)
  have hrow : ∀ j : ℕ, HasSum (fun k : ℕ => a (j, k)) (-Real.log (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2)) :=
    fun j => by
      have hj := hfac j
      exact Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hj.1]; exact hj.2)
  have hL := s5a_hasSum_neg_log_euler_factor h0 h1
  have hsumm : Summable a := by
    rw [summable_prod_of_nonneg ha0]
    refine ⟨fun j => (hrow j).summable, ?_⟩
    simp_rw [fun j => (hrow j).tsum_eq]
    exact hL.summable
  have hval : HasSum a (Real.log (π * x) - Real.log (Real.sin (π * x))) := by
    have h := hsumm.hasSum
    have h' := h.prod_fiberwise hrow
    rw [h'.unique hL] at h
    exact h
  -- 交换次序，固定 k 对 j 求和
  have hswap : HasSum (a ∘ Prod.swap) (Real.log (π * x) - Real.log (Real.sin (π * x))) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hval
  refine hswap.prod_fiberwise (fun k => ?_)
  have hz := (s5a_hasSum_zeta_shift k).mul_left (x ^ (2 * (k + 1)) / ((k : ℝ) + 1))
  convert hz using 1
  funext j
  simp only [Function.comp_apply, Prod.swap_prod_mk, ha]
  rw [div_pow, ← pow_mul, ← pow_mul]
  field_simp

/-- $\log\theta-\log\sin\theta=\sum_k(2k+3)c_{k+1}\theta^{2k+2}$，$0<\theta<\pi$。 -/
theorem s5a_hasSum_log_sub_log_sin {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) :
    HasSum (fun k : ℕ => (2 * (k : ℝ) + 3) * lobCoeff (k + 1) * θ ^ (2 * k + 2))
      (Real.log θ - Real.log (Real.sin θ)) := by
  have hx0 : 0 < θ / π := div_pos h0 pi_pos
  have hx1 : θ / π < 1 := (div_lt_one pi_pos).2 h1
  have h := s5a_hasSum_log_div_sin_pi_mul hx0 hx1
  rw [mul_div_cancel₀ θ pi_ne_zero] at h
  convert h using 1
  funext k
  have e : 2 * (k + 1) = 2 * k + 2 := by ring
  rw [e, div_pow]
  push_cast
  field_simp
  ring

/-- 本模块内部：级数部分 $S(z)=\sum_k c_{k+1}z^{2k+3}$。 -/
private noncomputable abbrev s5a_S (z : ℝ) : ℝ := ∑' k : ℕ, lobCoeff (k + 1) * z ^ (2 * (k + 1) + 1)

/-- $S$ 在 $(-r,r)$（$r<\pi$）内逐项求导：$S'(y)=\sum_k(2k+3)c_{k+1}y^{2k+2}$。 -/
private theorem s5a_hasDerivAt_S {r y : ℝ} (hr0 : 0 < r) (hr : r < π) (hy : y ∈ Set.Ioo (-r) r) :
    HasDerivAt s5a_S (∑' k : ℕ, (2 * (k : ℝ) + 3) * lobCoeff (k + 1) * y ^ (2 * k + 2)) y := by
  have hu := (s5a_hasSum_log_sub_log_sin hr0 hr).summable
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-r) r)
    (g := fun (k : ℕ) (z : ℝ) => lobCoeff (k + 1) * z ^ (2 * (k + 1) + 1))
    (g' := fun (k : ℕ) (z : ℝ) => (2 * (k : ℝ) + 3) * lobCoeff (k + 1) * z ^ (2 * k + 2))
    (u := fun k : ℕ => (2 * (k : ℝ) + 3) * lobCoeff (k + 1) * r ^ (2 * k + 2)) hu isOpen_Ioo
    isPreconnected_Ioo (fun k z _ => ?_) (fun k z hz => ?_) (y₀ := 0) ⟨by linarith, hr0⟩ ?_ hy
  · have hd := (hasDerivAt_pow (2 * (k + 1) + 1) z).const_mul (lobCoeff (k + 1))
    convert hd using 1
    have e : 2 * (k + 1) + 1 - 1 = 2 * k + 2 := by omega
    rw [e]
    push_cast
    ring
  · have hc := s5a_lobCoeff_nonneg (k + 1)
    have hz' : |z| ≤ r := abs_le.2 ⟨hz.1.le, hz.2.le⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
    gcongr
  · simp

/-- $\theta-\theta\log(2\theta)$ 在全体实数上连续（`Real.log 0 = 0` 下 $\theta=0$ 处取 $0$）。 -/
theorem s5a_continuous_lobMain : Continuous lobMain := by
  have e : lobMain = fun θ => θ - 2⁻¹ * ((2 * θ) * Real.log (2 * θ)) := by
    funext θ
    unfold lobMain
    ring
  rw [e]
  exact continuous_id.sub (((continuous_const.mul continuous_id).mul_log).const_mul _)

/-- $(\theta-\theta\log(2\theta))'=-\log(2\theta)$，$\theta>0$。 -/
theorem s5a_hasDerivAt_lobMain {θ : ℝ} (h0 : 0 < θ) :
    HasDerivAt lobMain (-Real.log (2 * θ)) θ := by
  have h2 : HasDerivAt (fun z : ℝ => 2 * z) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have hd : HasDerivAt (fun z => z - z * Real.log (2 * z))
      (1 - (1 * Real.log (2 * θ) + θ * (2 / (2 * θ)))) θ :=
    (hasDerivAt_id' θ).sub ((hasDerivAt_id' θ).mul (h2.log (by positivity)))
  have e : 1 - (1 * Real.log (2 * θ) + θ * (2 / (2 * θ))) = -Real.log (2 * θ) := by
    field_simp
    ring
  rw [e] at hd
  exact hd

/-! ### 展开式与精度 -/

/-- 展开式：$0<\theta<\pi$ 时 $\sum_{k\ge1}c_k\theta^{2k+1}=\Lambda(\theta)-\theta+\theta\log(2\theta)$。
求和下标从 $0$ 起，第 $k$ 项对应 $c_{k+1}\theta^{2k+3}$。 -/
theorem hasSum_lobachevsky_bernoulli {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) :
    HasSum (fun k : ℕ => lobCoeff (k + 1) * θ ^ (2 * (k + 1) + 1)) (lobachevsky θ - lobMain θ) := by
  -- 原稿第 561 行只说「标准级数展开」。下面的证法为常规补全：先由 Euler 乘积得
  -- S'(y) = log y - log sin y，再由中值定理得 Λ - lobMain - S 在 [0, θ] 上为常数 0。
  have hsum : Summable (fun k : ℕ => lobCoeff (k + 1) * θ ^ (2 * (k + 1) + 1)) := by
    refine Summable.of_nonneg_of_le (fun k => by have := s5a_lobCoeff_nonneg (k + 1); positivity)
      (fun k => ?_) ((s5a_hasSum_log_sub_log_sin h0 h1).summable.mul_left θ)
    have hc := s5a_lobCoeff_nonneg (k + 1)
    have e : θ ^ (2 * (k + 1) + 1) = θ * θ ^ (2 * k + 2) := by ring
    rw [e]
    have hk : (1 : ℝ) ≤ 2 * (k : ℝ) + 3 := by have := k.cast_nonneg (α := ℝ); linarith
    have hp : 0 ≤ lobCoeff (k + 1) * (θ * θ ^ (2 * k + 2)) := by positivity
    nlinarith
  suffices hS : s5a_S θ = lobachevsky θ - lobMain θ by
    rw [← hS]
    exact hsum.hasSum
  set r := (θ + π) / 2 with hr
  have hr0 : 0 < r := by linarith
  have hrπ : r < π := by linarith
  have hθr : θ < r := by linarith
  set H : ℝ → ℝ := fun z => lobachevsky z - lobMain z - s5a_S z with hH
  have hcont : ContinuousOn H (Set.Icc 0 θ) := by
    intro z hz
    have hzr : z ∈ Set.Ioo (-r) r := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact ((continuous_lobachevsky.continuousAt.sub s5a_continuous_lobMain.continuousAt).sub
      (s5a_hasDerivAt_S hr0 hrπ hzr).continuousAt).continuousWithinAt
  have hderiv : ∀ y ∈ Set.Ioo 0 θ, HasDerivAt H 0 y := by
    intro y hy
    have hyπ : y < π := by linarith [hy.2]
    have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 hyπ
    have hyr : y ∈ Set.Ioo (-r) r := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hd := ((hasDerivAt_lobachevsky hsin.ne').sub (s5a_hasDerivAt_lobMain hy.1)).sub
      (s5a_hasDerivAt_S hr0 hrπ hyr)
    rw [(s5a_hasSum_log_sub_log_sin hy.1 hyπ).tsum_eq,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sin y),
      Real.log_mul two_ne_zero hsin.ne', Real.log_mul two_ne_zero hy.1.ne'] at hd
    convert hd using 1
    ring
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope H (fun _ => (0 : ℝ)) h0 hcont hderiv
  have hH0 : H 0 = 0 := by
    simp [hH, lobachevsky_zero, lobMain, s5a_S]
  have hHθ : H θ = 0 := by
    rw [sub_zero, eq_div_iff h0.ne', hH0, sub_zero] at hc
    linarith
  simp only [hH] at hHθ
  linarith

/-- `lobPartial` 里从 $1$ 起的和改写成从 $0$ 起的和，与 `hasSum_lobachevsky_bernoulli` 的下标对齐。 -/
theorem s5a_sum_Icc_eq_sum_range (n : ℕ) (θ : ℝ) :
    ∑ k ∈ Finset.Icc 1 n, lobCoeff k * θ ^ (2 * k + 1) =
      ∑ i ∈ Finset.range n, lobCoeff (i + 1) * θ ^ (2 * (i + 1) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- 下界：各项为正，部分和不超过 $\Lambda(\theta)$。 -/
theorem lobPartial_le_lobachevsky (n : ℕ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) :
    lobPartial n θ ≤ lobachevsky θ := by
  have h := sum_le_hasSum (Finset.range n)
    (fun k _ => by have := s5a_lobCoeff_nonneg (k + 1); positivity)
    (hasSum_lobachevsky_bernoulli h0 h1)
  unfold lobPartial
  rw [s5a_sum_Icc_eq_sum_range]
  linarith

/-- 余项的逐项界：$q=(\theta/\pi)^2$，$m=i+n+1$ 时
$c_m\theta^{2m+1}\le\frac{\pi^2}{6}\cdot\frac{\theta q^{n+1}}{(n+1)(2n+3)}\,q^i$。 -/
private theorem s5a_tail_term_le (n i : ℕ) {θ : ℝ} (h0 : 0 < θ) :
    lobCoeff (i + n + 1) * θ ^ (2 * (i + n + 1) + 1) ≤
      π ^ 2 / 6 * θ * ((θ / π) ^ 2) ^ (n + 1) / (((n : ℝ) + 1) * (2 * n + 3)) *
        ((θ / π) ^ 2) ^ i := by
  set m := i + n + 1 with hm
  set q := (θ / π) ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hc := s5a_lobCoeff_mul_pi_pow_le (k := m) (by omega)
  have hpow : θ ^ (2 * m + 1) = θ * q ^ m * π ^ (2 * m) := by
    rw [hq, ← pow_mul, div_pow, pow_succ]
    field_simp
  have hmR : (m : ℝ) = (i : ℝ) + n + 1 := by rw [hm]; push_cast; ring
  have hden : ((n : ℝ) + 1) * (2 * n + 3) ≤ (m : ℝ) * (2 * m + 1) := by
    rw [hmR]
    have := i.cast_nonneg (α := ℝ)
    have := n.cast_nonneg (α := ℝ)
    nlinarith
  have hdpos : 0 < ((n : ℝ) + 1) * (2 * n + 3) := by positivity
  have hqm : q ^ m = q ^ (n + 1) * q ^ i := by rw [← pow_add]; congr 1; omega
  rw [hpow]
  calc lobCoeff m * (θ * q ^ m * π ^ (2 * m))
      = (lobCoeff m * π ^ (2 * m)) * (θ * q ^ m) := by ring
    _ ≤ π ^ 2 / 6 / ((m : ℝ) * (2 * m + 1)) * (θ * q ^ m) := by
        gcongr
    _ ≤ π ^ 2 / 6 / (((n : ℝ) + 1) * (2 * n + 3)) * (θ * q ^ m) := by
        gcongr
    _ = π ^ 2 / 6 * θ * q ^ (n + 1) / (((n : ℝ) + 1) * (2 * n + 3)) * q ^ i := by
        rw [hqm]
        ring

/-- 上界：$0<\theta\le\pi/2$ 时余项不超过 $3\theta(\theta/\pi)^{2n+2}/((n+1)(2n+3))$。
（由 $\zeta(2k)\le\pi^2/6$ 与 $\sum_{k>n}q^k/(k(2k+1))\le\frac43\,q^{n+1}/((n+1)(2n+3))$，$q=(\theta/\pi)^2\le1/4$；
常数 $\frac{\pi^2}{6}\cdot\frac43\approx2.19$ 放宽到 $3$。） -/
theorem lobachevsky_le_lobPartial_add (n : ℕ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π / 2) :
    lobachevsky θ ≤
      lobPartial n θ + 3 * θ * (θ / π) ^ (2 * n + 2) / (((n : ℝ) + 1) * (2 * n + 3)) := by
  have h1' : θ < π := by linarith [pi_pos]
  set f : ℕ → ℝ := fun k => lobCoeff (k + 1) * θ ^ (2 * (k + 1) + 1) with hf
  have hS := hasSum_lobachevsky_bernoulli h0 h1'
  have htail := (hasSum_nat_add_iff' n).2 hS
  set q := (θ / π) ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hq4 : q ≤ 1 / 4 := by
    have hx : θ / π ≤ 1 / 2 := by rw [div_le_iff₀ pi_pos]; linarith
    have hx0 : 0 ≤ θ / π := by positivity
    rw [hq]
    nlinarith
  set C := π ^ 2 / 6 * θ * q ^ (n + 1) / (((n : ℝ) + 1) * (2 * n + 3)) with hC
  have hC0 : 0 ≤ C := by positivity
  have hgeo := (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left C
  have hle := hasSum_le (fun i => ?_) htail hgeo
  · -- C (1-q)⁻¹ ≤ 4C/3 ≤ 3θ q^{n+1}/((n+1)(2n+3))
    have hinv : (1 - q)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hπ2 : π ^ 2 ≤ 27 / 2 := by nlinarith [pi_lt_d2, pi_pos]
    have hdpos : 0 < ((n : ℝ) + 1) * (2 * n + 3) := by positivity
    have hfin : C * (1 - q)⁻¹ ≤ 3 * θ * (θ / π) ^ (2 * n + 2) / (((n : ℝ) + 1) * (2 * n + 3)) := by
      have e : (θ / π) ^ (2 * n + 2) = q ^ (n + 1) := by rw [hq, ← pow_mul]; ring_nf
      rw [e]
      calc C * (1 - q)⁻¹ ≤ C * (4 / 3) := by gcongr
        _ ≤ 3 * θ * q ^ (n + 1) / (((n : ℝ) + 1) * (2 * n + 3)) := by
          rw [hC, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hdpos]
          have : 0 ≤ θ * q ^ (n + 1) := by positivity
          nlinarith
    unfold lobPartial
    rw [s5a_sum_Icc_eq_sum_range]
    linarith
  · exact s5a_tail_term_le n i h0

/-! ### 求值用的系数值

$c_3,\dots,c_{10}$ 的有理值，由 `bernoulli'` 的递推定义逐个算出 $B_6,\dots,B_{20}$。 -/

private theorem s5a_bernoulli'_five : bernoulli' 5 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by decide)

private theorem s5a_bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, s5a_bernoulli'_five,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial]

private theorem s5a_bernoulli'_seven : bernoulli' 7 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by decide)

private theorem s5a_bernoulli'_eight : bernoulli' 8 = -1 / 30 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, s5a_bernoulli'_five, s5a_bernoulli'_six, s5a_bernoulli'_seven,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial]

private theorem s5a_bernoulli'_nine : bernoulli' 9 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by decide)

private theorem s5a_bernoulli'_ten : bernoulli' 10 = 5 / 66 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, s5a_bernoulli'_five, s5a_bernoulli'_six, s5a_bernoulli'_seven, s5a_bernoulli'_eight, s5a_bernoulli'_nine,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial]

private theorem s5a_bernoulli'_eleven : bernoulli' 11 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by decide)

private theorem s5a_bernoulli'_twelve : bernoulli' 12 = -691 / 2730 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, s5a_bernoulli'_five, s5a_bernoulli'_six, s5a_bernoulli'_seven, s5a_bernoulli'_eight, s5a_bernoulli'_nine, s5a_bernoulli'_ten, s5a_bernoulli'_eleven,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial]

private theorem s5a_bernoulli'_thirteen : bernoulli' 13 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by decide)

private theorem s5a_bernoulli'_fourteen : bernoulli' 14 = 7 / 6 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, s5a_bernoulli'_five, s5a_bernoulli'_six, s5a_bernoulli'_seven, s5a_bernoulli'_eight, s5a_bernoulli'_nine, s5a_bernoulli'_ten, s5a_bernoulli'_eleven, s5a_bernoulli'_twelve, s5a_bernoulli'_thirteen,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial]

private theorem s5a_bernoulli'_fifteen : bernoulli' 15 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by decide)

private theorem s5a_bernoulli'_sixteen : bernoulli' 16 = -3617 / 510 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, s5a_bernoulli'_five, s5a_bernoulli'_six, s5a_bernoulli'_seven, s5a_bernoulli'_eight, s5a_bernoulli'_nine, s5a_bernoulli'_ten, s5a_bernoulli'_eleven, s5a_bernoulli'_twelve, s5a_bernoulli'_thirteen, s5a_bernoulli'_fourteen, s5a_bernoulli'_fifteen,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial]

private theorem s5a_bernoulli'_seventeen : bernoulli' 17 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by decide)

private theorem s5a_bernoulli'_eighteen : bernoulli' 18 = 43867 / 798 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, s5a_bernoulli'_five, s5a_bernoulli'_six, s5a_bernoulli'_seven, s5a_bernoulli'_eight, s5a_bernoulli'_nine, s5a_bernoulli'_ten, s5a_bernoulli'_eleven, s5a_bernoulli'_twelve, s5a_bernoulli'_thirteen, s5a_bernoulli'_fourteen, s5a_bernoulli'_fifteen, s5a_bernoulli'_sixteen, s5a_bernoulli'_seventeen,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial]

private theorem s5a_bernoulli'_nineteen : bernoulli' 19 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by decide)

private theorem s5a_bernoulli'_twenty : bernoulli' 20 = -174611 / 330 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, s5a_bernoulli'_five, s5a_bernoulli'_six, s5a_bernoulli'_seven, s5a_bernoulli'_eight, s5a_bernoulli'_nine, s5a_bernoulli'_ten, s5a_bernoulli'_eleven, s5a_bernoulli'_twelve, s5a_bernoulli'_thirteen, s5a_bernoulli'_fourteen, s5a_bernoulli'_fifteen, s5a_bernoulli'_sixteen, s5a_bernoulli'_seventeen, s5a_bernoulli'_eighteen, s5a_bernoulli'_nineteen,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem s5a_lobCoeff_three : lobCoeff 3 = 1 / 19845 := by
  rw [lobCoeff, bernoulli_eq_bernoulli'_of_ne_one (by decide), s5a_bernoulli'_six]
  norm_num [Nat.factorial]

theorem s5a_lobCoeff_four : lobCoeff 4 = 1 / 340200 := by
  rw [lobCoeff, bernoulli_eq_bernoulli'_of_ne_one (by decide), s5a_bernoulli'_eight]
  norm_num [Nat.factorial]

theorem s5a_lobCoeff_five : lobCoeff 5 = 1 / 5145525 := by
  rw [lobCoeff, bernoulli_eq_bernoulli'_of_ne_one (by decide), s5a_bernoulli'_ten]
  norm_num [Nat.factorial]

theorem s5a_lobCoeff_six : lobCoeff 6 = 691 / 49804004250 := by
  rw [lobCoeff, bernoulli_eq_bernoulli'_of_ne_one (by decide), s5a_bernoulli'_twelve]
  norm_num [Nat.factorial]

theorem s5a_lobCoeff_seven : lobCoeff 7 = 2 / 1915538625 := by
  rw [lobCoeff, bernoulli_eq_bernoulli'_of_ne_one (by decide), s5a_bernoulli'_fourteen]
  norm_num [Nat.factorial]

theorem s5a_lobCoeff_eight : lobCoeff 8 = 3617 / 44287253010000 := by
  rw [lobCoeff, bernoulli_eq_bernoulli'_of_ne_one (by decide), s5a_bernoulli'_sixteen]
  norm_num [Nat.factorial]

theorem s5a_lobCoeff_nine : lobCoeff 9 = 43867 / 6665459527101375 := by
  rw [lobCoeff, bernoulli_eq_bernoulli'_of_ne_one (by decide), s5a_bernoulli'_eighteen]
  norm_num [Nat.factorial]

theorem s5a_lobCoeff_ten : lobCoeff 10 = 174611 / 321579187711031250 := by
  rw [lobCoeff, bernoulli_eq_bernoulli'_of_ne_one (by decide), s5a_bernoulli'_twenty]
  norm_num [Nat.factorial]

/-- $\pi$ 的九位小数界，由 Mathlib 的二十位小数界 `pi_gt_d20` 放宽。 -/
theorem s5a_pi_gt : (3.14159265 : ℝ) < π := lt_trans (by norm_num) pi_gt_d20

/-- $\pi$ 的九位小数界，由 Mathlib 的二十位小数界 `pi_lt_d20` 放宽。 -/
theorem s5a_pi_lt : π < (3.14159266 : ℝ) := lt_trans pi_lt_d20 (by norm_num)

/-- $\log y$ 的级数上界：记 $x=1-y$，$\lvert x\rvert<1$ 时
$\log y\le-\sum_{i<n}x^{i+1}/(i+1)+\lvert x\rvert^{n+1}/(1-\lvert x\rvert)$。 -/
theorem s5a_log_le_series {y : ℝ} (n : ℕ) (hy : |1 - y| < 1) :
    Real.log y ≤ -(∑ i ∈ Finset.range n, (1 - y) ^ (i + 1) / ((i : ℝ) + 1)) +
      |1 - y| ^ (n + 1) / (1 - |1 - y|) := by
  have h := Real.abs_log_sub_add_sum_range_le hy n
  rw [sub_sub_cancel] at h
  linarith [(abs_le.1 h).2]

/-- $\log y$ 的级数下界：记 $x=1-y$，$\lvert x\rvert<1$ 时
$\log y\ge-\sum_{i<n}x^{i+1}/(i+1)-\lvert x\rvert^{n+1}/(1-\lvert x\rvert)$。 -/
theorem s5a_series_le_log {y : ℝ} (n : ℕ) (hy : |1 - y| < 1) :
    -(∑ i ∈ Finset.range n, (1 - y) ^ (i + 1) / ((i : ℝ) + 1)) -
      |1 - y| ^ (n + 1) / (1 - |1 - y|) ≤ Real.log y := by
  have h := Real.abs_log_sub_add_sum_range_le hy n
  rw [sub_sub_cancel] at h
  linarith [(abs_le.1 h).1]


/-! ### 求值的锚点

用上面的精度定理能推出的两个值，钉住整套求值不是空的：$\Lambda(\pi/6)\approx0.5074708$（与第 275 行
$1/2<A<51/100$ 相容），$\Lambda(\pi/4)\approx0.4579828$（与第 275、346 行 $4/9<C<23/50$ 相容）。 -/

/-- 锚点：$0.507470<\Lambda(\pi/6)<0.507472$。 -/
theorem lobachevsky_pi_div_six_sharp :
    507470 / 1000000 < lobachevsky (π / 6) ∧ lobachevsky (π / 6) < 507472 / 1000000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  have hθ0 : 0 < π / 6 := by positivity
  have hlow := lobPartial_le_lobachevsky 3 hθ0 (by linarith [pi_pos])
  have hup := lobachevsky_le_lobPartial_add 3 hθ0 (by linarith [pi_pos])
  -- 部分和展开成 π/6 - (π/6)·log(π/3) + c₁(π/6)³ + c₂(π/6)⁵ + c₃(π/6)⁷
  have hP : lobPartial 3 (π / 6) = π / 6 - π / 6 * Real.log (π / 3) +
      1 / 18 * (π / 6) ^ 3 + 1 / 900 * (π / 6) ^ 5 + 1 / 19845 * (π / 6) ^ 7 := by
    unfold lobPartial lobMain
    rw [s5a_sum_Icc_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
      lobCoeff_one, lobCoeff_two, s5a_lobCoeff_three]
    rw [show 2 * (π / 6) = π / 3 by ring]
    ring
  have hR : 3 * (π / 6) * (π / 6 / π) ^ (2 * 3 + 2) / ((((3 : ℕ) : ℝ) + 1) * (2 * ((3 : ℕ) : ℝ) + 3)) =
      π / 6 * (1 / 20155392) := by
    rw [show π / 6 / π = 1 / 6 by field_simp]
    norm_num
    ring
  rw [hP] at hlow hup
  rw [hR] at hup
  -- log(π/3) 夹在 log(a/3) 与 log(b/3) 之间，两端用级数界
  have hLup : Real.log (π / 3) ≤ 0.0461176 := by
    have h := s5a_log_le_series (y := (3.14159266 : ℝ) / 3) 6 (by norm_num [abs_lt])
    rw [abs_of_neg (by norm_num)] at h
    norm_num [Finset.sum_range_succ] at h
    have hm := Real.log_le_log (by positivity) (show π / 3 ≤ (3.14159266 : ℝ) / 3 by linarith)
    linarith
  have hLlow : (0.046117595 : ℝ) ≤ Real.log (π / 3) := by
    have h := s5a_series_le_log (y := (3.14159265 : ℝ) / 3) 6 (by norm_num [abs_lt])
    rw [abs_of_neg (by norm_num)] at h
    norm_num [Finset.sum_range_succ] at h
    have hm := Real.log_le_log (by norm_num) (show (3.14159265 : ℝ) / 3 ≤ π / 3 by linarith)
    linarith
  have hm1 : π / 6 * Real.log (π / 3) ≤ 3.14159266 / 6 * 0.0461176 :=
    mul_le_mul (by linarith) hLup (by linarith) (by norm_num)
  have hm2 : 3.14159265 / 6 * 0.046117595 ≤ π / 6 * Real.log (π / 3) :=
    mul_le_mul (by linarith) hLlow (by norm_num) (by linarith)
  have hp3 : ((3.14159265 : ℝ) / 6) ^ 3 ≤ (π / 6) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hp5 : ((3.14159265 : ℝ) / 6) ^ 5 ≤ (π / 6) ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
  have hp7 : ((3.14159265 : ℝ) / 6) ^ 7 ≤ (π / 6) ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith) 7
  have hq3 : (π / 6) ^ 3 ≤ ((3.14159266 : ℝ) / 6) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hq5 : (π / 6) ^ 5 ≤ ((3.14159266 : ℝ) / 6) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
  have hq7 : (π / 6) ^ 7 ≤ ((3.14159266 : ℝ) / 6) ^ 7 := pow_le_pow_left₀ (by positivity) (by linarith) 7
  norm_num at hp3 hp5 hp7 hq3 hq5 hq7 hm1 hm2
  constructor <;> linarith

/-- 锚点：$0.457982<\Lambda(\pi/4)<0.457984$。 -/
theorem lobachevsky_pi_div_four_sharp :
    457982 / 1000000 < lobachevsky (π / 4) ∧ lobachevsky (π / 4) < 457984 / 1000000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  have hθ0 : 0 < π / 4 := by positivity
  have hlow := lobPartial_le_lobachevsky 4 hθ0 (by linarith [pi_pos])
  have hup := lobachevsky_le_lobPartial_add 4 hθ0 (by linarith [pi_pos])
  -- 部分和展开成 π/4 - (π/4)·log(π/2) + c₁(π/4)³ + … + c₄(π/4)⁹
  have hP : lobPartial 4 (π / 4) = π / 4 - π / 4 * Real.log (π / 2) +
      1 / 18 * (π / 4) ^ 3 + 1 / 900 * (π / 4) ^ 5 + 1 / 19845 * (π / 4) ^ 7 +
      1 / 340200 * (π / 4) ^ 9 := by
    unfold lobPartial lobMain
    rw [s5a_sum_Icc_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
      lobCoeff_one, lobCoeff_two, s5a_lobCoeff_three, s5a_lobCoeff_four]
    rw [show 2 * (π / 4) = π / 2 by ring]
    ring
  have hR : 3 * (π / 4) * (π / 4 / π) ^ (2 * 4 + 2) /
      ((((4 : ℕ) : ℝ) + 1) * (2 * ((4 : ℕ) : ℝ) + 3)) = π / 4 * (3 / 57671680) := by
    rw [show π / 4 / π = 1 / 4 by field_simp]
    norm_num
    ring
  rw [hP] at hlow hup
  rw [hR] at hup
  -- log(π/2) = log(π/3) - log(2/3)，两项分别用级数界
  have hsplit : Real.log (π / 2) = Real.log (π / 3) - Real.log (2 / 3) := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    congr 1
    field_simp
  have hLup : Real.log (π / 3) ≤ 0.0461176 := by
    have h := s5a_log_le_series (y := (3.14159266 : ℝ) / 3) 6 (by norm_num [abs_lt])
    rw [abs_of_neg (by norm_num)] at h
    norm_num [Finset.sum_range_succ] at h
    have hm := Real.log_le_log (by positivity) (show π / 3 ≤ (3.14159266 : ℝ) / 3 by linarith)
    linarith
  have hLlow : (0.046117595 : ℝ) ≤ Real.log (π / 3) := by
    have h := s5a_series_le_log (y := (3.14159265 : ℝ) / 3) 6 (by norm_num [abs_lt])
    rw [abs_of_neg (by norm_num)] at h
    norm_num [Finset.sum_range_succ] at h
    have hm := Real.log_le_log (by norm_num) (show (3.14159265 : ℝ) / 3 ≤ π / 3 by linarith)
    linarith
  have hT : (-0.40546512 : ℝ) ≤ Real.log (2 / 3) ∧ Real.log (2 / 3) ≤ -0.40546509 := by
    have h1 := s5a_series_le_log (y := (2 / 3 : ℝ)) 16 (by norm_num [abs_lt])
    have h2 := s5a_log_le_series (y := (2 / 3 : ℝ)) 16 (by norm_num [abs_lt])
    rw [abs_of_pos (by norm_num)] at h1 h2
    norm_num [Finset.sum_range_succ] at h1 h2
    constructor <;> linarith
  have hL2up : Real.log (π / 2) ≤ 0.45158272 := by rw [hsplit]; linarith [hT.1]
  have hL2low : (0.451582685 : ℝ) ≤ Real.log (π / 2) := by rw [hsplit]; linarith [hT.2]
  have hm1 : π / 4 * Real.log (π / 2) ≤ 3.14159266 / 4 * 0.45158272 :=
    mul_le_mul (by linarith) hL2up (by linarith) (by norm_num)
  have hm2 : 3.14159265 / 4 * 0.451582685 ≤ π / 4 * Real.log (π / 2) :=
    mul_le_mul (by linarith) hL2low (by norm_num) (by linarith)
  have hp3 : ((3.14159265 : ℝ) / 4) ^ 3 ≤ (π / 4) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hp5 : ((3.14159265 : ℝ) / 4) ^ 5 ≤ (π / 4) ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
  have hp7 : ((3.14159265 : ℝ) / 4) ^ 7 ≤ (π / 4) ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith) 7
  have hp9 : ((3.14159265 : ℝ) / 4) ^ 9 ≤ (π / 4) ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith) 9
  have hq3 : (π / 4) ^ 3 ≤ ((3.14159266 : ℝ) / 4) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hq5 : (π / 4) ^ 5 ≤ ((3.14159266 : ℝ) / 4) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
  have hq7 : (π / 4) ^ 7 ≤ ((3.14159266 : ℝ) / 4) ^ 7 := pow_le_pow_left₀ (by positivity) (by linarith) 7
  have hq9 : (π / 4) ^ 9 ≤ ((3.14159266 : ℝ) / 4) ^ 9 := pow_le_pow_left₀ (by positivity) (by linarith) 9
  norm_num at hp3 hp5 hp7 hp9 hq3 hq5 hq7 hq9 hm1 hm2
  constructor <;> linarith

end LinearVolumeBound
