module

public import LinearVolumeBound.CurvatureComparison

/-!
# 命题 4.1：分情况讨论与水平积分边（原稿第 270、296 至 332 行）

命题 4.1（第 270 行）：「若 $S/\pi\in\{0,1,2,5,6,7,8\}$，或 $S=4\pi$ 且八个角均不超过 $5\pi/6$，则
$\Phi<41/10$。第 3 节交替分支中高度为 $3$ 的水平积分边上亦满足 $E_{e^{-6}}<41/10$。」

八个角已模 $\pi$ 归约到 $[0,\pi)$（第 3 节第 191 行），总角 $S$ 是 $\pi$ 的整数倍。由第 280 行，只需对单个
匹配 $k$ 证明匹配和小于 $41/10$；记第 $i$ 个配对角和 $w_i = x_i + y_{i+k}$。

分情况（原稿顺序）：
1. 第 296 至 312 行：$S\le 2\pi$、四个 $w_i\le\pi$，用曲率比较（`CurvatureComparison.lean`）。
2. 第 314 行：$S\le 2\pi$、有一个 $w_i>\pi$。
3. 第 316 行：$S\ge 5\pi$。
4. 第 318 至 330 行：$S=4\pi$、八个角都不超过 $5\pi/6$。
5. 第 332 行：水平积分边 $E_{e^{-6}}$。

**注**：第 316 行提到的「唯一边界例外（$S=5\pi$ 且四个配对均取极端端点）」要求某个配对角和等于 $2\pi$，
即两个角都等于 $\pi$。角在 $[0,\pi)$ 内时 $w_i<2\pi$，这个例外不会出现；本文件照 $[0,\pi)$ 陈述。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset

/-! ### 记号 -/

/-- 八个角都已模 $\pi$ 归约到 $[0,\pi)$（原稿第 191 行）。 -/
def Reduced (x y : Fin 4 → ℝ) : Prop :=
  (∀ i, x i ∈ Set.Ico 0 π) ∧ (∀ j, y j ∈ Set.Ico 0 π)

/-- 总角 $S=\sum x_i+\sum y_j$。 -/
noncomputable def totalAngle (x y : Fin 4 → ℝ) : ℝ :=
  ∑ i, x i + ∑ j, y j

/-- 第 $k$ 个匹配的第 $i$ 个配对角和 $w_i = x_i + y_{i+k}$。 -/
def pairSum (x y : Fin 4 → ℝ) (k i : Fin 4) : ℝ :=
  x i + y (i + k)

/-! ### 情形 1（第 296 至 312 行）：$S\le 2\pi$、四个角和都不超过 $\pi$ -/

/-- 每个配对 $f\le g(w_i)$（第 282 行），再用曲率比较的结论 `gSum_lt_of_le_two`。 -/
theorem matchingSum_lt_of_all_le_pi {x y : Fin 4 → ℝ} (hxy : Reduced x y) {n : ℕ} (hn : n ≤ 2)
    (hS : totalAngle x y = n * π) (k : Fin 4) (hle : ∀ i, pairSum x y k i ≤ π) :
    matchingSum x y k < 41 / 10 := by
  sorry

/-! ### 情形 2（第 314 行）：$S\le 2\pi$、有一个角和大于 $\pi$ -/

/-- 「则余下三配对角和之和至多为 $\pi$」（实际严格小于 $\pi$：$S - w_i < 2\pi - \pi$）。 -/
theorem sum_erase_pairSum_lt_pi {x y : Fin 4 → ℝ} (hxy : Reduced x y) {n : ℕ} (hn : n ≤ 2)
    (hS : totalAngle x y = n * π) (k i : Fin 4) (hi : π < pairSum x y k i) :
    ∑ j ∈ univ.erase i, pairSum x y k j < π := by
  sorry

/-- 「于是整个匹配和小于 $A+17\pi/15$」：大于 $\pi$ 的那一对 $f\le A$（第 282 行），其余三对
$f\le g(w)\le\frac{17}{15}w$（`gFun_le_mul`）。 -/
theorem matchingSum_lt_of_one_gt_pi {x y : Fin 4 → ℝ} (hxy : Reduced x y) {n : ℕ} (hn : n ≤ 2)
    (hS : totalAngle x y = n * π) (k i : Fin 4) (hi : π < pairSum x y k i) :
    matchingSum x y k < lobachevsky (π / 6) + 17 * π / 15 := by
  sorry

/-- 「$A+17\pi/15<51/100+17\pi/15<41/10$」。 -/
theorem lobachevsky_pi_div_six_add_lt : lobachevsky (π / 6) + 17 * π / 15 < 41 / 10 := by
  sorry

/-! ### 情形 3（第 316 行）：$S\ge 5\pi$ -/

/-- 「若 $S\ge 5\pi$，则至少有两个配对角和大于 $\pi$」：每个 $w_i<2\pi$，若至多一个大于 $\pi$，总和
$<2\pi+3\pi$。 -/
theorem exists_two_pairSum_gt_pi {x y : Fin 4 → ℝ} (hxy : Reduced x y) (hS : 5 * π ≤ totalAngle x y)
    (k : Fin 4) :
    ∃ i j, i ≠ j ∧ π < pairSum x y k i ∧ π < pairSum x y k j := by
  sorry

/-- 「故匹配和不超过 $2(147/100)+2(51/100)$」：两个大于 $\pi$ 的配对各 $f\le A<51/100$，其余每对
$f<147/100$（$w\le\pi$ 时 $f\le g<147/100$，$w>\pi$ 时 $f\le A$）。第 318 行「同上一段即得界」也用它。 -/
theorem matchingSum_lt_of_two_gt_pi {x y : Fin 4 → ℝ} (hxy : Reduced x y) (k i j : Fin 4) (hij : i ≠ j)
    (hi : π < pairSum x y k i) (hj : π < pairSum x y k j) :
    matchingSum x y k < 2 * (147 / 100) + 2 * (51 / 100) := by
  sorry

/-- 「$2(147/100)+2(51/100)<41/10$」。 -/
theorem two_mul_add_two_mul_lt : 2 * (147 / 100 : ℝ) + 2 * (51 / 100) < 41 / 10 := by
  norm_num

/-! ### 情形 4（第 318 至 330 行）：$S=4\pi$、八个角都不超过 $5\pi/6$ -/

/-- 「若所有配对角和不超过 $\pi$，则它们全为 $\pi$，和为 $0$」。 -/
theorem matchingSum_eq_zero_of_all_le_pi {x y : Fin 4 → ℝ} (hxy : Reduced x y)
    (hS : totalAngle x y = 4 * π) (k : Fin 4) (hle : ∀ i, pairSum x y k i ≤ π) :
    (∀ i, pairSum x y k i = π) ∧ matchingSum x y k = 0 := by
  sorry

/-- 上界函数 $H(t)=-A+\Lambda(\pi/6+t)-2\Lambda(t)$（原稿第 321 行）。 -/
noncomputable def hFun (t : ℝ) : ℝ :=
  -lobachevsky (π / 6) + lobachevsky (π / 6 + t) - 2 * lobachevsky t

/-- 「余下情形恰有一对等于 $\pi+t$（$0<t\le 2\pi/3$）」：两个角都不超过 $5\pi/6$，所以 $t\le 2\pi/3$。 -/
theorem le_two_pi_div_three_of_le {x y t : ℝ} (hx : x ≤ 5 * π / 6) (hy : y ≤ 5 * π / 6)
    (ht : x + y = π + t) : t ≤ 2 * π / 3 := by
  sorry

/-- 「其最大值在容许端点 $(5\pi/6,\pi/6+t)$ 处取得，上界为 $H(t)$」：角和 $\pi+t$、两角都在
$[0,5\pi/6]$ 时 $f(x,y)\le H(t)$。容许区间是 $x\in[\pi/6+t,5\pi/6]$；$\Lambda(x)+\Lambda(w-x)$ 在 $x<w/2$
递减、$x>w/2$ 递增（第 282 行的同一导数），最大值在端点。 -/
theorem pairF_le_hFun {x y t : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 5 * π / 6) (hy0 : 0 ≤ y) (hy1 : y ≤ 5 * π / 6)
    (ht0 : 0 < t) (ht : x + y = π + t) : pairF x y ≤ hFun t := by
  sorry

/-- 「当 $\pi/3\le t\le\pi/2$ 时明显有 $H(t)\le -A$」：$\Lambda(\pi/6+t)\le 0$（$\pi/6+t\in[\pi/2,2\pi/3]$），
$\Lambda(t)\ge 0$。 -/
theorem hFun_le_neg_of_mem {t : ℝ} (h0 : π / 3 ≤ t) (h1 : t ≤ π / 2) : hFun t ≤ -lobachevsky (π / 6) := by
  sorry

/-- 「$H'(t)=\log(2\sin^2 t/\sin(\pi/6+t))$」，在 $\pi/2\le t\le 2\pi/3$ 内陈述（那里 $\sin t$、$\sin(\pi/6+t)$
都为正）。 -/
theorem hasDerivAt_hFun {t : ℝ} (h0 : π / 2 ≤ t) (h1 : t ≤ 2 * π / 3) :
    HasDerivAt hFun (Real.log (2 * Real.sin t ^ 2 / Real.sin (π / 6 + t))) t := by
  sorry

/-- 「$>0$」：$\pi/2\le t\le 2\pi/3$ 时 $2\sin^2 t>\sin(\pi/6+t)$。 -/
theorem hFun_deriv_pos {t : ℝ} (h0 : π / 2 ≤ t) (h1 : t ≤ 2 * π / 3) :
    0 < Real.log (2 * Real.sin t ^ 2 / Real.sin (π / 6 + t)) := by
  sorry

/-- 「$H(2\pi/3)=-B$」。 -/
theorem hFun_two_pi_div_three : hFun (2 * π / 3) = -lobachevsky (π / 3) := by
  sorry

/-- 「故 $H(t)\le H(2\pi/3)=-B$」（$\pi/2\le t\le 2\pi/3$）。 -/
theorem hFun_le_neg_B {t : ℝ} (h0 : π / 2 ≤ t) (h1 : t ≤ 2 * π / 3) : hFun t ≤ -lobachevsky (π / 3) := by
  sorry

/-- 「这两段中匹配和均小于 $3(147/100)-1/3<41/10$」：$\pi/3\le t\le 2\pi/3$ 时。 -/
theorem matchingSum_lt_of_one_eq_mid {x y : Fin 4 → ℝ} (hxy : Reduced x y)
    (h56 : (∀ i, x i ≤ 5 * π / 6) ∧ (∀ j, y j ≤ 5 * π / 6))
    (k i : Fin 4) {t : ℝ} (hi : pairSum x y k i = π + t) (ht0 : π / 3 ≤ t) (ht1 : t ≤ 2 * π / 3)
    (hrest : ∀ j, j ≠ i → pairSum x y k j ≤ π) :
    matchingSum x y k < 3 * (147 / 100) - 1 / 3 := by
  sorry

/-- 「$3(147/100)-1/3<41/10$」。 -/
theorem three_mul_sub_lt : 3 * (147 / 100 : ℝ) - 1 / 3 < 41 / 10 := by
  norm_num

/-- 「当 $0\le t\le\pi/3$ 时 $H(t)\le 0$」：$\Lambda(\pi/6+t)\le A$，$\Lambda(t)\ge 0$。 -/
theorem hFun_nonpos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 3) : hFun t ≤ 0 := by
  sorry

/-- 「$g(\pi-z)=2\Lambda((\pi-z)/2)+2\Lambda(z)$」。 -/
theorem gFun_pi_sub (z : ℝ) : gFun (π - z) = 2 * lobachevsky ((π - z) / 2) + 2 * lobachevsky z := by
  sorry

/-- 「在 $[0,t]$ 上凹」：$t\le\pi/3$ 时 $z\mapsto g(\pi-z)$ 在 $[0,t]$ 上凹（$\pi-z\in[2\pi/3,\pi]$，
落在 `concaveOn_gFun` 的区间里）。 -/
theorem concaveOn_gFun_pi_sub {t : ℝ} (ht : t ≤ π / 3) :
    ConcaveOn ℝ (Set.Icc 0 t) (fun z => gFun (π - z)) := by
  sorry

/-- 「由 Jensen 不等式，记 $z=t/3$」：三个 $z_j\ge 0$、$\sum z_j=t\le\pi/3$ 时
$\sum g(\pi-z_j)\le 3g(\pi-t/3)$。 -/
theorem sum_gFun_pi_sub_le {t : ℝ} (ht : t ≤ π / 3) (z : Fin 3 → ℝ) (hz : ∀ j, 0 ≤ z j)
    (hsum : ∑ j, z j = t) :
    ∑ j, gFun (π - z j) ≤ 3 * gFun (π - t / 3) := by
  sorry

/-- 「$\Lambda((\pi-z)/2)\le(z/2)\log 2$」：$\Lambda((\pi-z)/2)=\int_{(\pi-z)/2}^{\pi/2}\log(2\sin w)\,dw$，
被积函数不超过 $\log 2$。在 $0\le z\le\pi$ 陈述。 -/
theorem lobachevsky_pi_sub_div_two_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ π) :
    lobachevsky ((π - z) / 2) ≤ z / 2 * Real.log 2 := by
  sorry

/-- 「$3g(\pi-z)\le 3z\log 2+6A\le\frac\pi3\log 2+6\cdot\frac{51}{100}<\frac{41}{10}$」（$0\le z\le\pi/9$）。 -/
theorem three_gFun_pi_sub_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ π / 9) :
    3 * gFun (π - z) ≤ 3 * z * Real.log 2 + 6 * lobachevsky (π / 6) ∧
      3 * z * Real.log 2 + 6 * lobachevsky (π / 6) ≤ π / 3 * Real.log 2 + 6 * (51 / 100) ∧
      π / 3 * Real.log 2 + 6 * (51 / 100) < 41 / 10 := by
  sorry

/-- 情形 4 最后一段的结论：$0<t\le\pi/3$ 时匹配和小于 $41/10$（余下三配对角和记为 $\pi-z_j$，
$z_j\ge 0$、$\sum z_j=t$）。 -/
theorem matchingSum_lt_of_one_eq_low {x y : Fin 4 → ℝ} (hxy : Reduced x y)
    (h56 : (∀ i, x i ≤ 5 * π / 6) ∧ (∀ j, y j ≤ 5 * π / 6)) (hS : totalAngle x y = 4 * π)
    (k i : Fin 4) {t : ℝ} (hi : pairSum x y k i = π + t) (ht0 : 0 < t) (ht1 : t ≤ π / 3)
    (hrest : ∀ j, j ≠ i → pairSum x y k j ≤ π) :
    matchingSum x y k < 41 / 10 := by
  sorry

/-! ### 命题 4.1 的前半 -/

/-- 单个匹配：命题 4.1 的条件下匹配和小于 $41/10$（汇总情形 1 至 4）。$S=8\pi$ 在 $[0,\pi)$ 内取不到，
照原稿列入条件，前提自相矛盾时结论平凡成立。 -/
theorem matchingSum_lt_prop41 {x y : Fin 4 → ℝ} (hxy : Reduced x y) {n : ℕ}
    (hS : totalAngle x y = n * π)
    (hcase : n ∈ ({0, 1, 2, 5, 6, 7, 8} : Finset ℕ) ∨
      (n = 4 ∧ (∀ i, x i ≤ 5 * π / 6) ∧ (∀ j, y j ≤ 5 * π / 6)))
    (k : Fin 4) :
    matchingSum x y k < 41 / 10 := by
  sorry

/-- 命题 4.1（前半，原稿第 270 行）：「若 $S/\pi\in\{0,1,2,5,6,7,8\}$，或 $S=4\pi$ 且八个角均不超过
$5\pi/6$，则 $\Phi<41/10$」。 -/
theorem octaPhi_lt_prop41 {x y : Fin 4 → ℝ} (hxy : Reduced x y) {n : ℕ}
    (hS : totalAngle x y = n * π)
    (hcase : n ∈ ({0, 1, 2, 5, 6, 7, 8} : Finset ℕ) ∨
      (n = 4 ∧ (∀ i, x i ≤ 5 * π / 6) ∧ (∀ j, y j ≤ 5 * π / 6))) :
    octaPhi x y < 41 / 10 := by
  sorry

/-! ### 情形 5（第 332 行）：水平积分边 $E_{e^{-6}}$

原文：「最后，水平积分边上 $\rho=e^{-6}<1/300$，由级数立得 $|\Lambda_\rho|\le\rho/(2(1-\rho))<1/598$。
式 (3.3) 中十六个交叉项总贡献至多 $8A$，八个径向项总贡献至多 $4/299$，于是
$E_{e^{-6}}\le 8A+4/299<41/10$。」 -/

/-- 径向正则化 Lobachevsky 函数 $\Lambda_\rho(t)=\frac12\sum_{n\ge 1}\rho^n\sin(2nt)/n^2$（原稿第 230 行）。
求和下标从 0 起，第 $n$ 项对应原稿的 $n+1$。 -/
noncomputable def lobachevskyRho (ρ t : ℝ) : ℝ :=
  1 / 2 * ∑' n : ℕ, ρ ^ (n + 1) * Real.sin (2 * (n + 1) * t) / ((n : ℝ) + 1) ^ 2

/-- $E_\rho=\sum_i\Lambda_\rho(x_i)+\sum_j\Lambda_\rho(y_j)-\frac12\sum_{i,j}\Lambda(x_i+y_j)$（原稿式 (3.3) 之后，
第 254 行）。 -/
noncomputable def eRho (ρ : ℝ) (x y : Fin 4 → ℝ) : ℝ :=
  ∑ i, lobachevskyRho ρ (x i) + ∑ j, lobachevskyRho ρ (y j) -
    1 / 2 * ∑ i, ∑ j, lobachevsky (x i + y j)

/-- 「$\rho=e^{-6}<1/300$」。 -/
theorem exp_neg_six_lt : Real.exp (-6) < 1 / 300 := by
  sorry

/-- 「由级数立得 $|\Lambda_\rho|\le\rho/(2(1-\rho))$」：$|\sin|\le 1$、$1/n^2\le 1$，再求几何级数。 -/
theorem abs_lobachevskyRho_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (t : ℝ) :
    |lobachevskyRho ρ t| ≤ ρ / (2 * (1 - ρ)) := by
  sorry

/-- 「$<1/598$」：$0\le\rho<1/300$ 时。 -/
theorem div_two_one_sub_lt {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1 / 300) : ρ / (2 * (1 - ρ)) < 1 / 598 := by
  sorry

/-- 「十六个交叉项总贡献至多 $8A$」。 -/
theorem cross_terms_le (x y : Fin 4 → ℝ) :
    -(1 / 2 * ∑ i, ∑ j, lobachevsky (x i + y j)) ≤ 8 * lobachevsky (π / 6) := by
  sorry

/-- 「八个径向项总贡献至多 $4/299$」。 -/
theorem radial_terms_le (x y : Fin 4 → ℝ) :
    ∑ i, lobachevskyRho (Real.exp (-6)) (x i) + ∑ j, lobachevskyRho (Real.exp (-6)) (y j) ≤ 4 / 299 := by
  sorry

/-- 「于是 $E_{e^{-6}}\le 8A+4/299<41/10$」（命题 4.1 后半，原稿第 270 行）。对任意实角成立。 -/
theorem eRho_exp_neg_six_lt (x y : Fin 4 → ℝ) :
    eRho (Real.exp (-6)) x y ≤ 8 * lobachevsky (π / 6) + 4 / 299 ∧
      8 * lobachevsky (π / 6) + 4 / 299 < 41 / 10 := by
  sorry

end LinearVolumeBound
