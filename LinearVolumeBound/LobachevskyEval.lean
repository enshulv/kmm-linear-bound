module

public import LinearVolumeBound.Lobachevsky
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Λ 的高精度求值（第 5 至 7 节数值表的基础设施）

第 5 节的表要 $\Lambda$ 在 $(0,\pi)$ 内、包括大于 $1$ 的自变量处、精度约 $10^{-6}$ 的值：
例如第 390 行 $G(0.830,1.728)<4.13060$，真值约 $4.1305707$，余量约 $2.9\times10^{-5}$，
而 $G$ 含 $3+2+6=11$ 份 $\Lambda$。第 7 节第 561 行说其中的 $\Lambda$ 值「由标准级数展开并配以余项界求得」，
没有说是哪一个级数；第 5 节没有说怎样求值。这里用的是 Clausen 函数在 $0$ 附近的展开

$$\Lambda(\theta)=\theta-\theta\log(2\theta)+\sum_{k\ge1}c_k\,\theta^{2k+1},\qquad
c_k=\frac{\lvert B_{2k}\rvert\,2^{2k}}{2k\,(2k+1)!}=\frac{\zeta(2k)}{k(2k+1)\pi^{2k}},\qquad 0<\theta<\pi,$$

$B_{2k}$ 是 Bernoulli 数。各项为正，所以部分和是下界；$\zeta(2k)\le\pi^2/6$ 给出几何型的上界余项。
在 $(0,\pi/2]$ 上公比至多 $1/4$，再用 $\Lambda(\pi-\theta)=-\Lambda(\theta)$ 把 $(\pi/2,\pi)$ 的自变量折回来。

这是原稿没有给出的求值方法（第 5 节的表、第 7 节第 561 行），属于为继续检查而补的做法。
证明路线（尚未写）：$\log(\sin\theta/\theta)=-\sum_k\zeta(2k)\theta^{2k}/(k\pi^{2k})$ 由 Euler 正弦乘积
（`Real.tendsto_euler_sin_prod`）与 $\zeta(2k)$ 的 Bernoulli 公式（`hasSum_zeta_nat`）得出，
再对右端逐项求导，用 `eq_lobachevsky_of_hasDerivAt` 式的导数唯一性接回 $\Lambda$。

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
  sorry

/-- 锚点：$c_2=\lvert B_4\rvert\cdot16/(4\cdot5!)=1/900$，即 $\zeta(4)/(10\pi^4)$。$B_4<0$，所以这条也钉住绝对值。 -/
theorem lobCoeff_two : lobCoeff 2 = 1 / 900 := by
  sorry

/-! ### 展开式与精度 -/

/-- $\Lambda(\pi-\theta)=-\Lambda(\theta)$：把 $(\pi/2,\pi)$ 的自变量折回 $(0,\pi/2)$。 -/
theorem lobachevsky_pi_sub (θ : ℝ) : lobachevsky (π - θ) = -lobachevsky θ := by
  sorry

/-- 展开式：$0<\theta<\pi$ 时 $\sum_{k\ge1}c_k\theta^{2k+1}=\Lambda(\theta)-\theta+\theta\log(2\theta)$。
求和下标从 $0$ 起，第 $k$ 项对应 $c_{k+1}\theta^{2k+3}$。 -/
theorem hasSum_lobachevsky_bernoulli {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) :
    HasSum (fun k : ℕ => lobCoeff (k + 1) * θ ^ (2 * (k + 1) + 1)) (lobachevsky θ - lobMain θ) := by
  sorry

/-- 下界：各项为正，部分和不超过 $\Lambda(\theta)$。 -/
theorem lobPartial_le_lobachevsky (n : ℕ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) :
    lobPartial n θ ≤ lobachevsky θ := by
  sorry

/-- 上界：$0<\theta\le\pi/2$ 时余项不超过 $3\theta(\theta/\pi)^{2n+2}/((n+1)(2n+3))$。
（由 $\zeta(2k)\le\pi^2/6$ 与 $\sum_{k>n}q^k/(k(2k+1))\le\frac43\,q^{n+1}/((n+1)(2n+3))$，$q=(\theta/\pi)^2\le1/4$；
常数 $\frac{\pi^2}{6}\cdot\frac43\approx2.19$ 放宽到 $3$。） -/
theorem lobachevsky_le_lobPartial_add (n : ℕ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π / 2) :
    lobachevsky θ ≤
      lobPartial n θ + 3 * θ * (θ / π) ^ (2 * n + 2) / (((n : ℝ) + 1) * (2 * n + 3)) := by
  sorry

/-! ### 求值的锚点

用上面的精度定理能推出的两个值，钉住整套求值不是空的：$\Lambda(\pi/6)\approx0.5074708$（与第 275 行
$1/2<A<51/100$ 相容），$\Lambda(\pi/4)\approx0.4579828$（与第 275、346 行 $4/9<C<23/50$ 相容）。 -/

/-- 锚点：$0.507470<\Lambda(\pi/6)<0.507472$。 -/
theorem lobachevsky_pi_div_six_sharp :
    507470 / 1000000 < lobachevsky (π / 6) ∧ lobachevsky (π / 6) < 507472 / 1000000 := by
  sorry

/-- 锚点：$0.457982<\Lambda(\pi/4)<0.457984$。 -/
theorem lobachevsky_pi_div_four_sharp :
    457982 / 1000000 < lobachevsky (π / 4) ∧ lobachevsky (π / 4) < 457984 / 1000000 := by
  sorry

end LinearVolumeBound
