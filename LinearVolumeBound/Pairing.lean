module

public import LinearVolumeBound.LobachevskyBounds

/-!
# 八角函数 Φ、配对函数 f 与单变量函数 g

原稿第 3 节式 (3.2) 把 6j 符号每一项的大小化成八角函数
$$\Phi = \sum_{i=1}^4 \Lambda(x_i) + \sum_{j=1}^4 \Lambda(y_j) - \frac12 \sum_{i,j=1}^4 \Lambda(x_i + y_j),$$
八个角 $x_i, y_j$ 都已模 π 归约到 $[0, \pi)$，总角 $S = \sum x_i + \sum y_j$ 是 π 的整数倍。
第 3 节随后定义配对函数 $f(s,t) = \Lambda(s) + \Lambda(t) - 2\Lambda(s+t)$，并指出 $\Phi = \frac14\sum_{i,j} f(x_i, y_j)$。

第 4 节（第 280 至 290 行）的匹配法：把 16 个配对分成 4 个完美匹配（第 $k$ 个取 $j \equiv i + k \pmod 4$），
$\Phi$ 是 4 个匹配和的算术平均；每个配对按角和 $w = x + y$ 压到单变量函数之下：
$w \le \pi$ 时 $f \le g(w) = 2\Lambda(w/2) - 2\Lambda(w)$，$w = \pi + t$ 时 $f \le -\Lambda(t)$。
第 4' 节（第 344 行）另用倍角公式证 $-\Lambda(w) \le g(w)$。

本文件只做这些定义、恒等式与单变量估计；$\sum g(w_i)$ 的曲率比较在下一个文件。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset

/-! ### 定义 -/

/-- 配对函数 $f(s,t) = \Lambda(s) + \Lambda(t) - 2\Lambda(s+t)$（原稿第 3 节，式 (3.2) 之后）。 -/
noncomputable def pairF (s t : ℝ) : ℝ :=
  lobachevsky s + lobachevsky t - 2 * lobachevsky (s + t)

/-- 八角函数 Φ（原稿式 (3.2)）。`x` 是四个 $x_i$，`y` 是四个 $y_j$。 -/
noncomputable def octaPhi (x y : Fin 4 → ℝ) : ℝ :=
  ∑ i, lobachevsky (x i) + ∑ j, lobachevsky (y j) - 1 / 2 * ∑ i, ∑ j, lobachevsky (x i + y j)

/-- 第 `k` 个完美匹配的和：$\sum_i f(x_i, y_{i+k})$，下标模 4（原稿第 4 节第 280 行）。 -/
noncomputable def matchingSum (x y : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  ∑ i, pairF (x i) (y (i + k))

/-- 单变量函数 $g(w) = 2\Lambda(w/2) - 2\Lambda(w)$（原稿第 4 节第 282 行）。 -/
noncomputable def gFun (w : ℝ) : ℝ :=
  2 * lobachevsky (w / 2) - 2 * lobachevsky w

/-! ### 恒等式 -/

/-- $\Phi = \frac14\sum_{i,j} f(x_i, y_j)$（原稿第 3 节）。 -/
theorem octaPhi_eq_sum_pairF (x y : Fin 4 → ℝ) :
    octaPhi x y = 1 / 4 * ∑ i, ∑ j, pairF (x i) (y j) := by
  sorry

/-- Φ 是四个匹配和的算术平均（原稿第 4 节第 280 行）。 -/
theorem octaPhi_eq_avg_matchingSum (x y : Fin 4 → ℝ) :
    octaPhi x y = 1 / 4 * ∑ k, matchingSum x y k := by
  sorry

/-- 推论：Φ 不超过四个匹配和中的最大者。只要每个匹配和都小于某个界，Φ 也小于它。 -/
theorem octaPhi_lt_of_matchingSum_lt (x y : Fin 4 → ℝ) (c : ℝ)
    (h : ∀ k, matchingSum x y k < c) : octaPhi x y < c := by
  sorry

/-! ### 单个配对的上界 -/

/-- 角和 $w = x + y \le \pi$ 时，$f(x,y) \le g(w)$，在中点 $x = y = w/2$ 取到（原稿第 4 节第 282 行）。 -/
theorem pairF_le_gFun {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ π) :
    pairF x y ≤ gFun (x + y) := by
  sorry

/-- 角和 $x + y = \pi + t$（$x, y \in [0, \pi]$）时，$f(x,y) \le -\Lambda(t)$，在端点取到（原稿第 4 节第 282 行）。 -/
theorem pairF_le_neg_lobachevsky {x y t : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ π) (hy0 : 0 ≤ y) (hy1 : y ≤ π)
    (ht : x + y = π + t) : pairF x y ≤ -lobachevsky t := by
  sorry

/-- $0 \le w \le \pi$ 时 $-\Lambda(w) \le g(w)$（原稿第 4' 节第 344 行，由倍角公式）。 -/
theorem neg_lobachevsky_le_gFun {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π) :
    -lobachevsky w ≤ gFun w := by
  sorry

/-! ### g 的性质 -/

theorem gFun_zero : gFun 0 = 0 := by
  sorry

theorem gFun_pi : gFun π = 0 := by
  sorry

/-- $g$ 的导数 $g'(w) = \log(8\sin(w/2)\cos^2(w/2))$，在 $0 < w < \pi$ 处成立（原稿第 4 节第 287 行）。
前提可满足，例如 $w = \pi/2$。 -/
theorem hasDerivAt_gFun {w : ℝ} (h0 : 0 < w) (h1 : w < π) :
    HasDerivAt gFun (Real.log (8 * Real.sin (w / 2) * Real.cos (w / 2) ^ 2)) w := by
  sorry

/-- $\max_{[0,\pi]} g < 147/100$（原稿第 4 节第 284 至 292 行）。 -/
theorem gFun_lt {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π) : gFun w < 147 / 100 := by
  sorry

/-- $g(w) \le \frac{17}{15} w$（原稿第 4 节第 314 行，由 $g' \le \log(16/(3\sqrt3)) < 17/15$）。 -/
theorem gFun_le_mul {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π) : gFun w ≤ 17 / 15 * w := by
  sorry

/-! ### 锚点 -/

/-- $g(\pi/2) = 2C$（原稿第 4 节第 290 行「$g(\pi/2) = 2C$」）。 -/
theorem gFun_pi_div_two : gFun (π / 2) = 2 * lobachevsky (π / 4) := by
  sorry

/-- 锚点：$8/9 < g(\pi/2) < 23/25$（由 $4/9 < C < 23/50$）。`gFun` 若写错，这一对界会证不出来。 -/
theorem gFun_pi_div_two_bounds : 8 / 9 < gFun (π / 2) ∧ gFun (π / 2) < 23 / 25 := by
  sorry

/-- 锚点：$f(\pi/4, \pi/4) = g(\pi/2) = 2C$，配对函数在中点取到 $g$。 -/
theorem pairF_pi_div_four : pairF (π / 4) (π / 4) = 2 * lobachevsky (π / 4) := by
  sorry

/-- 锚点：八个角全取 $3\pi/8$ 时 $\Phi = 8(\Lambda(\pi/4) + \Lambda(3\pi/8)) = c_{\mathrm{abs}}$
（原稿第 4' 节第 346 行「八角全取 $3\pi/8$ 时等号成立」）。 -/
theorem octaPhi_const_three_pi_div_eight :
    octaPhi (fun _ => 3 * π / 8) (fun _ => 3 * π / 8) =
      8 * (lobachevsky (π / 4) + lobachevsky (3 * π / 8)) := by
  sorry

/-- 锚点：上一条的数值，$5 < \Phi < 29/5$（由 $C$ 与 $\Lambda(3\pi/8)$ 的有理界）。 -/
theorem octaPhi_const_three_pi_div_eight_bounds :
    5 < octaPhi (fun _ => 3 * π / 8) (fun _ => 3 * π / 8) ∧
      octaPhi (fun _ => 3 * π / 8) (fun _ => 3 * π / 8) < 29 / 5 := by
  sorry

end LinearVolumeBound
