module

public import LinearVolumeBound.Lobachevsky

/-!
# Λ 的 Fourier 展开

原稿第 230 行定义径向正则化 Lobachevsky 函数
$$\Lambda_\rho(t) = \frac12 \sum_{n \ge 1} \frac{\rho^n \sin(2nt)}{n^2},\qquad 0 \le \rho \le 1,$$
第 233 行说「显然 $\Lambda_1 = \Lambda$」，即
$$\Lambda(t) = \frac12 \sum_{n \ge 1} \frac{\sin(2nt)}{n^2}.$$
第 4 节第 276、278 行用它算 $B = \Lambda(\pi/3)$ 与 $C = \Lambda(\pi/4)$ 的级数，第 4' 节第 346 行用它的交错级数。

原稿第 233 行只说「显然」，没有给证明，所以本文件的证法不受原稿约束。这一处登记在
`docs/证明分析/推断登记.md`。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

/-- Λ 的 Fourier 展开 $\Lambda(t) = \frac12\sum_{n\ge1}\sin(2nt)/n^2$（原稿第 230、233 行，$\Lambda_1 = \Lambda$）。
求和下标 `n : ℕ` 对应原稿的 $n+1$。 -/
theorem hasSum_lobachevsky (t : ℝ) :
    HasSum (fun n : ℕ => Real.sin (2 * ((n : ℝ) + 1) * t) / (2 * ((n : ℝ) + 1) ^ 2))
      (lobachevsky t) := by
  sorry

end LinearVolumeBound
