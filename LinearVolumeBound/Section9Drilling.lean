module

public import LinearVolumeBound.Section8Numeric
public import LinearVolumeBound.LobachevskyBounds

/-!
# 第 9 节第一步（钻孔体积）与定理 1.2 的数值部分（原稿第 664、674 至 700、793 至 799 行）

- 第 664 行：$s=\log(4/3)$、$L=s/2$、$z=\tanh(L/2)=7-4\sqrt3$、$E=\pi(49z/24-L)$。
- 第 674 至 698 行：Hodgson–Kerckhoff 的体积增量公式（文献 [11]，阶段 4 以公理接入）里积分的数值上界
  $\Delta V<7/25$。本文件把积分当作给定的实积分，证明「积分下限大于 $16/25$」与「积分值乘 $k/4$ 小于 $7/25$」。
- 第 700 行：$v_3>7/25$ 与「$j$ 必有限」的算术。$v_3$ 是正则理想四面体体积，等于 $3\Lambda(\pi/3)$（标准事实，
  原稿只写 $v_3\approx 1.0149$）；Adams 的体积下界属于文献 [1]，阶段 4 接入。
- 第 793 至 799 行：$E$ 的级数与 $103/(2E)<6000$。
-/

@[expose] public section

namespace LinearVolumeBound

open Real MeasureTheory intervalIntegral

/-! ### 记号（第 664 行） -/

/-- $s=\log(4/3)$。 -/
noncomputable def sepS : ℝ := Real.log (4 / 3)

/-- $z=\tanh(L/2)$。 -/
noncomputable def zN : ℝ := Real.tanh (lenL / 2)

/-- $E=\pi(49z/24-L)$。 -/
noncomputable def coreE : ℝ := π * (49 * zN / 24 - lenL)

/-- 「$L=s/2$」。 -/
theorem lenL_eq_half_sepS : lenL = sepS / 2 := by
  sorry

/-- 「$z=\tanh(L/2)=7-4\sqrt3$」。 -/
theorem zN_eq : zN = 7 - 4 * Real.sqrt 3 := by
  sorry

/-! ### 第一步（第 674 至 698 行）：$\Delta V<7/25$ -/

/-- $B(z')=kz'(1-z'^2)/(1+z'^2)$，$k=3.3957$（原稿第 674 行；与第 8 节的 $k=33957/10000$ 同值）。 -/
noncomputable def hkB (z : ℝ) : ℝ := tubeK * z * (1 - z ^ 2) / (1 + z ^ 2)

/-- 被积函数分子 $N=2z'^2(3-z'^2)(z'^4+4z'^2-1)$（原稿第 677、688 行）。 -/
noncomputable def hkN (z : ℝ) : ℝ := 2 * z ^ 2 * (3 - z ^ 2) * (z ^ 4 + 4 * z ^ 2 - 1)

/-- 被积函数分母 $D=(1+z'^2)^2(6z'^2-z'^4-1)$（原稿第 677、688 行）。 -/
noncomputable def hkD (z : ℝ) : ℝ := (1 + z ^ 2) ^ 2 * (6 * z ^ 2 - z ^ 4 - 1)

/-- 「由 $\operatorname{artanh}x\le x+x^3/[3(1-x^2)]$ 得 $s=2\operatorname{artanh}(1/7)<36/125$」。 -/
theorem sepS_lt : sepS = 2 * Real.artanh (1 / 7) ∧ sepS < 36 / 125 := by
  sorry

/-- 「$B(16/25)>\frac{339}{100}\cdot\frac{16}{25}\cdot\frac{369}{881}>\frac{22}{7}\cdot\frac{36}{125}>2\pi L$」。 -/
theorem hkB_sixteen_twentyfifths_gt :
    339 / 100 * (16 / 25) * (369 / 881) < hkB (16 / 25) ∧
    22 / 7 * (36 / 125) < 339 / 100 * (16 / 25 : ℝ) * (369 / 881) ∧
    2 * π * lenL < 22 / 7 * (36 / 125) := by
  sorry

/-- 「反函数取递减支」：$B$ 在 $[z_{\mathrm{pk}},1]$ 上严格减，$z_{\mathrm{pk}}=\sqrt{\sqrt5-2}<16/25$ 是 $B$ 在 $(0,1)$ 内唯一的极大点。 -/
theorem hkB_strictAntiOn :
    Real.sqrt (Real.sqrt 5 - 2) < 16 / 25 ∧
      StrictAntiOn hkB (Set.Icc (Real.sqrt (Real.sqrt 5 - 2)) 1) := by
  sorry

/-- 「从而积分下限大于 $16/25$」：递减支上 $B(z_0)=2\pi\ell$、$\ell\le L$ 时 $z_0>16/25$。 -/
theorem lower_limit_gt {ℓ z₀ : ℝ} (hℓ : ℓ ≤ lenL) (hz0 : Real.sqrt (Real.sqrt 5 - 2) ≤ z₀) (hz1 : z₀ ≤ 1)
    (hB : hkB z₀ = 2 * π * ℓ) : 16 / 25 < z₀ := by
  sorry

/-- 「令 $x=1-z'$，直接展开有 $(1-2x^2-x^3)D-N=x^4[(1-z')z'^6+7z'^5+2z'^4+(9z'-5)z'^2+z'+2]$」。 -/
theorem hk_poly_identity (z : ℝ) :
    (1 - 2 * (1 - z) ^ 2 - (1 - z) ^ 3) * hkD z - hkN z =
      (1 - z) ^ 4 * ((1 - z) * z ^ 6 + 7 * z ^ 5 + 2 * z ^ 4 + (9 * z - 5) * z ^ 2 + z + 2) := by
  sorry

/-- 「$\ge 0$」：$z'\in[16/25,1]$ 时方括号非负。 -/
theorem hk_bracket_nonneg {z : ℝ} (h0 : 16 / 25 ≤ z) (h1 : z ≤ 1) :
    0 ≤ (1 - z) * z ^ 6 + 7 * z ^ 5 + 2 * z ^ 4 + (9 * z - 5) * z ^ 2 + z + 2 := by
  sorry

/-- 「在 $[16/25,1]$ 上 $N,D>0$」。 -/
theorem hkN_hkD_pos {z : ℝ} (h0 : 16 / 25 ≤ z) (h1 : z ≤ 1) : 0 < hkN z ∧ 0 < hkD z := by
  sorry

/-- 「将被积函数放大为 $1-2x^2-x^3$」。 -/
theorem hk_integrand_le {z : ℝ} (h0 : 16 / 25 ≤ z) (h1 : z ≤ 1) :
    hkN z / hkD z ≤ 1 - 2 * (1 - z) ^ 2 - (1 - z) ^ 3 := by
  sorry

/-- 「并积分」：$\int_{16/25}^1(1-2x^2-x^3)\,dz'=\frac{9}{25}-\frac23\left(\frac{9}{25}\right)^3-\frac14\left(\frac{9}{25}\right)^4$。 -/
theorem integral_hk_majorant :
    ∫ z in (16 / 25 : ℝ)..1, (1 - 2 * (1 - z) ^ 2 - (1 - z) ^ 3) =
      9 / 25 - 2 / 3 * (9 / 25) ^ 3 - 1 / 4 * (9 / 25) ^ 4 := by
  sorry

/-- 「舍去末尾非正项，结合 $k/4<17/20$ 得 $\Delta V\le\frac{17}{20}\left[\frac{9}{25}-\frac23\left(\frac{9}{25}\right)^3\right]<\frac{7}{25}$」。 -/
theorem delta_v_numeric :
    tubeK / 4 < 17 / 20 ∧ (17 / 20 : ℝ) * (9 / 25 - 2 / 3 * (9 / 25) ^ 3) < 7 / 25 := by
  sorry

/-- 第一步的结论：积分下限 $z_0\in[16/25,1]$ 时，$\frac k4\int_{z_0}^1 N/D\,dz'<\frac{7}{25}$。 -/
theorem delta_v_lt {z₀ : ℝ} (h0 : 16 / 25 ≤ z₀) (h1 : z₀ ≤ 1) :
    tubeK / 4 * ∫ z in z₀..1, hkN z / hkD z < 7 / 25 := by
  sorry

/-- 「大于 $\operatorname{artanh}(1/2)\approx 0.549>0.531$」。 -/
theorem artanh_half_gt : (531 / 1000 : ℝ) < Real.artanh (1 / 2) := by
  sorry

/-- 「$v_3\approx 1.0149>7/25$」：$v_3=3\Lambda(\pi/3)$。 -/
theorem three_lobachevsky_pi_div_three_gt : (7 / 25 : ℝ) < 3 * lobachevsky (π / 3) := by
  sorry

/-- 「经 $j$ 次后流形有 $j+1$ 个尖点，体积至多为 $V_K+7j/25$；而……体积至少为 $(j+1)v_3$。故 $j$ 必有限」：
$v>7/25$ 且 $(j+1)v\le V+7j/25$ 时 $j\le V/(v-7/25)$。 -/
theorem drill_count_le {v V : ℝ} (hv : 7 / 25 < v) (j : ℕ) (h : (j + 1) * v ≤ V + 7 * j / 25) :
    (j : ℝ) ≤ V / (v - 7 / 25) := by
  sorry

/-! ### 定理 1.2 的数值（第 793 至 799 行） -/

/-- 「由正项级数展开 $E=2\pi\sum_{n\ge1}\left(4n-\frac{1}{2n+1}\right)z^{2n+1}$」。下标从 0 起，第 $n$ 项对应原稿的 $n+1$。 -/
theorem hasSum_coreE :
    HasSum (fun n : ℕ => 2 * π * (4 * ((n : ℝ) + 1) - 1 / (2 * ((n : ℝ) + 1) + 1)) * zN ^ (2 * (n + 1) + 1))
      coreE := by
  sorry

/-- 「代入 $z>287/4000$、$\pi>157/50$」中的 $z>287/4000$。 -/
theorem zN_gt : (287 / 4000 : ℝ) < zN := by
  sorry

/-- 「取前两项……立得 $103/(2E)<6000$」。 -/
theorem coreE_bound : 0 < coreE ∧ 103 / (2 * coreE) < 6000 := by
  sorry

end LinearVolumeBound
