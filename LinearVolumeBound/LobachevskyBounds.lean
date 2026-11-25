module

public import LinearVolumeBound.LobachevskyFourier
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Λ 在三个点上的有理界（照原稿第 4、4' 节的论证）

原稿第 4 节第 274 至 278 行给出
$$\frac12 < A < \frac{51}{100},\qquad 0 < C < \frac{23}{50},\qquad 0 < \Lambda(3\pi/8) < \frac{263}{1000},$$
其中 $A = \Lambda(\pi/6)$、$B = \Lambda(\pi/3)$、$C = \Lambda(\pi/4)$（第 272 行）。第 4' 节第 346 行另给下界
$C > 4/9$、$\Lambda(3\pi/8) > 3/16$。

本文件照原稿的论证逐步写成陈述，每条注释标原稿原文：

- **$B$ 与 $A$**（第 278 行）：「由 Fourier 级数 $B = (\sqrt3/4)\sum_{j\ge0}[(3j+1)^{-2} - (3j+2)^{-2}]$：
  前两项给出下界；取前三项后，余项逐项小于 $2/(3j+1)^3$，以首项加积分控制得余项小于
  $2/10^3 + 1/(3\cdot10^2)$，配合 $173/100 < \sqrt3 < 26/15$ 即得 $1/3 < B < 17/50$，从而有上述 $A$ 的界。」
- **$C$ 的上界**（第 278 行）：「对交错级数 $2C = 1 - 1/3^2 + 1/5^2 - \cdots$ 截断至正项 $1/13^2$ 即得 $C < 23/50$。」
- **$\Lambda(3\pi/8)$ 的上界**（第 278 行）：「令 $v = \pi/8$，由 $\log\cos t \le -t^2/2$ 得
  $\Lambda(3\pi/8) = \int_0^v \log(2\cos t)\,dt \le v\log2 - v^3/6$，代入 $157/50 < \pi < 22/7$ 与 $\log2 < 347/500$ 即可。」
- **$C$ 的下界**（第 346 行）：「由交错级数前两项得 $C > 4/9$」。
- **$\Lambda(3\pi/8)$ 的下界**（第 346 行）：「由 $\cos(\pi/8) > \sqrt3/2$ 与 $\log\sqrt3 > 1/2$ 得
  $\Lambda(3\pi/8) \ge (\pi/8)\log(2\cos(\pi/8)) > 3/16$」。

这六个界同时是 Λ 的绝对数值锚点，把 Λ 在三个点上的值钉到约 1% 以内；定义写对最终靠被积函数与原稿
逐字一致加唯一性定理，见 `docs/决策/阶段与审查.md`〈数值锚点的保证范围〉。

另一套不走 Fourier 级数的证法在 `LinearVolumeBound/Alt/LobachevskyBoundsElementary.lean`，只作交叉验证。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

/-! ### 原稿用到的有理界 -/

/-- $173/100 < \sqrt3 < 26/15$（原稿第 278 行）。 -/
theorem sqrt_three_bounds : 173 / 100 < Real.sqrt 3 ∧ Real.sqrt 3 < 26 / 15 := by
  sorry

/-- $157/50 < \pi < 22/7$（原稿第 278 行）。 -/
theorem pi_bounds_manuscript : 157 / 50 < π ∧ π < 22 / 7 := by
  sorry

/-- $\log 2 < 347/500$（原稿第 278 行）。 -/
theorem log_two_lt_manuscript : Real.log 2 < 347 / 500 := by
  sorry

/-! ### $B = \Lambda(\pi/3)$ 与 $A = \Lambda(\pi/6)$（原稿第 278 行） -/

/-- $B$ 的级数第 $j$ 项（不含因子 $\sqrt3/4$）：$(3j+1)^{-2} - (3j+2)^{-2}$。 -/
noncomputable def bTerm (j : ℕ) : ℝ :=
  1 / (3 * (j : ℝ) + 1) ^ 2 - 1 / (3 * (j : ℝ) + 2) ^ 2

/-- 「由 Fourier 级数 $B = (\sqrt3/4)\sum_{j\ge0}[(3j+1)^{-2} - (3j+2)^{-2}]$」。
由 `hasSum_lobachevsky` 在 $t = \pi/3$ 处按 $n \bmod 3$ 分组得到。 -/
theorem hasSum_lobachevsky_pi_div_three :
    HasSum (fun j : ℕ => Real.sqrt 3 / 4 * bTerm j) (lobachevsky (π / 3)) := by
  sorry

/-- 级数各项为正（「前两项给出下界」与「余项」估计都要用）。 -/
theorem bTerm_pos (j : ℕ) : 0 < bTerm j := by
  sorry

/-- 「前两项给出下界」：$B \ge (\sqrt3/4)(\text{第 0 项} + \text{第 1 项})$。 -/
theorem sqrt_three_div_four_mul_two_terms_le :
    Real.sqrt 3 / 4 * (bTerm 0 + bTerm 1) ≤ lobachevsky (π / 3) := by
  sorry

/-- 「余项逐项小于 $2/(3j+1)^3$」。 -/
theorem bTerm_lt (j : ℕ) : bTerm j < 2 / (3 * (j : ℝ) + 1) ^ 3 := by
  sorry

/-- 「以首项加积分控制得余项小于 $2/10^3 + 1/(3\cdot10^2)$」：从第 3 项（$3j+1 = 10$）起，
$\sum_{j\ge3} 2/(3j+1)^3 \le 2/10^3 + \int_3^\infty 2/(3x+1)^3\,dx = 2/10^3 + 1/(3\cdot10^2)$。
原稿的做法是首项单列、其余用积分控制，Lean 证明照此做。 -/
theorem tsum_tail_le :
    ∑' j : ℕ, 2 / (3 * ((j : ℝ) + 3) + 1) ^ 3 ≤ 2 / 10 ^ 3 + 1 / (3 * 10 ^ 2) := by
  sorry

/-- 「取前三项后」：$B \le (\sqrt3/4)(\text{第 0、1、2 项} + 2/10^3 + 1/(3\cdot10^2))$。 -/
theorem lobachevsky_pi_div_three_le_three_terms :
    lobachevsky (π / 3) ≤
      Real.sqrt 3 / 4 * (bTerm 0 + bTerm 1 + bTerm 2 + (2 / 10 ^ 3 + 1 / (3 * 10 ^ 2))) := by
  sorry

/-- 「配合 $173/100 < \sqrt3 < 26/15$ 即得 $1/3 < B$」。 -/
theorem one_third_lt_lobachevsky_pi_div_three : 1 / 3 < lobachevsky (π / 3) := by
  sorry

/-- 「配合 $173/100 < \sqrt3 < 26/15$ 即得 $B < 17/50$」。 -/
theorem lobachevsky_pi_div_three_lt : lobachevsky (π / 3) < 17 / 50 := by
  sorry

/-- 「从而有上述 $A$ 的界」：$1/2 < A$（由 $B = 2A/3$，`lobachevsky_pi_div_three`）。 -/
theorem one_half_lt_lobachevsky_pi_div_six : 1 / 2 < lobachevsky (π / 6) := by
  sorry

/-- 「从而有上述 $A$ 的界」：$A < 51/100$。 -/
theorem lobachevsky_pi_div_six_lt : lobachevsky (π / 6) < 51 / 100 := by
  sorry

/-! ### $C = \Lambda(\pi/4)$（原稿第 278、346 行） -/

/-- 交错级数 $2C = 1 - 1/3^2 + 1/5^2 - \cdots$（原稿第 278 行），写成 $C = \sum_n (-1)^n/(2(2n+1)^2)$。
由 `hasSum_lobachevsky` 在 $t = \pi/4$ 处得到（$\sin(n\pi/2)$ 只在奇数 $n$ 非零）。 -/
theorem hasSum_lobachevsky_pi_div_four :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / (2 * (2 * (n : ℝ) + 1) ^ 2)) (lobachevsky (π / 4)) := by
  sorry

/-- 「截断至正项 $1/13^2$」：交错级数的部分和截在正项处是上界，
$2C \le 1 - 1/3^2 + 1/5^2 - 1/7^2 + 1/9^2 - 1/11^2 + 1/13^2$。 -/
theorem two_mul_lobachevsky_pi_div_four_le :
    2 * lobachevsky (π / 4) ≤
      1 - 1 / 3 ^ 2 + 1 / 5 ^ 2 - 1 / 7 ^ 2 + 1 / 9 ^ 2 - 1 / 11 ^ 2 + 1 / 13 ^ 2 := by
  sorry

/-- 「即得 $C < 23/50$」。 -/
theorem lobachevsky_pi_div_four_lt : lobachevsky (π / 4) < 23 / 50 := by
  sorry

/-- 「由交错级数前两项」（第 346 行）：交错级数的部分和截在负项处是下界，$2C \ge 1 - 1/3^2$。 -/
theorem one_sub_one_ninth_le_two_mul_lobachevsky_pi_div_four :
    1 - 1 / 3 ^ 2 ≤ 2 * lobachevsky (π / 4) := by
  sorry

/-- 「得 $C > 4/9$」（第 346 行）。 -/
theorem four_ninths_lt_lobachevsky_pi_div_four : 4 / 9 < lobachevsky (π / 4) := by
  sorry

/-! ### $\Lambda(3\pi/8)$（原稿第 278、346 行） -/

/-- 「$\Lambda(3\pi/8) = \int_0^v \log(2\cos t)\,dt$」，$v = \pi/8$（原稿第 278 行）。 -/
theorem lobachevsky_three_pi_div_eight_eq :
    lobachevsky (3 * π / 8) = ∫ t in (0 : ℝ)..(π / 8), Real.log (2 * Real.cos t) := by
  sorry

/-- 「$\log\cos t \le -t^2/2$」（原稿第 278 行），在 $\lvert t\rvert < \pi/2$ 处陈述（那里 $\cos t > 0$，
不碰 `log` 的约定值）。前提可满足，例如 $t = 0$。 -/
theorem log_cos_le {t : ℝ} (h : |t| < π / 2) : Real.log (Real.cos t) ≤ -t ^ 2 / 2 := by
  sorry

/-- 「得 $\Lambda(3\pi/8) \le v\log2 - v^3/6$」，$v = \pi/8$。 -/
theorem lobachevsky_three_pi_div_eight_le :
    lobachevsky (3 * π / 8) ≤ π / 8 * Real.log 2 - (π / 8) ^ 3 / 6 := by
  sorry

/-- 「代入 $157/50 < \pi < 22/7$ 与 $\log2 < 347/500$ 即可」：$\Lambda(3\pi/8) < 263/1000$。 -/
theorem lobachevsky_three_pi_div_eight_lt : lobachevsky (3 * π / 8) < 263 / 1000 := by
  sorry

/-- 「$\cos(\pi/8) > \sqrt3/2$」（第 346 行）。 -/
theorem sqrt_three_div_two_lt_cos_pi_div_eight : Real.sqrt 3 / 2 < Real.cos (π / 8) := by
  sorry

/-- 「$\log\sqrt3 > 1/2$」（第 346 行）。 -/
theorem one_half_lt_log_sqrt_three : 1 / 2 < Real.log (Real.sqrt 3) := by
  sorry

/-- 「$\Lambda(3\pi/8) \ge (\pi/8)\log(2\cos(\pi/8))$」（第 346 行）。 -/
theorem pi_div_eight_mul_log_le_lobachevsky_three_pi_div_eight :
    π / 8 * Real.log (2 * Real.cos (π / 8)) ≤ lobachevsky (3 * π / 8) := by
  sorry

/-- 「$> 3/16$」（第 346 行）。 -/
theorem three_sixteenths_lt_lobachevsky_three_pi_div_eight :
    3 / 16 < lobachevsky (3 * π / 8) := by
  sorry

end LinearVolumeBound
