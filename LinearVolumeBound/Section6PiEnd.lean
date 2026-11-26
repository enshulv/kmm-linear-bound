module

public import LinearVolumeBound.Section7Lemma

/-!
# 第 6 节（一）：$\Lambda_\rho\le\Lambda_+$ 与 $\pi$-端角（原稿第 443 至 458 行）

第 6 节在 $0\le\rho\le1$ 上控制 $S=3\pi$ 且至少一角取到端点 $0$ 或 $\pi$ 时的 $E_\rho$。本文件写前半：

1. 第 447 行：$\Lambda_+=\max\{\Lambda,0\}$；径向导数的符号由 $\sin2t$ 决定，于是 $\Lambda_\rho\le\Lambda_+$。
2. 第 449 至 452 行：第四行角为 $\pi$ 时，$E_\rho$ 写成十二项平均，每项不超过 $Q(s,t)$。
3. 第 455 至 458 行：$Q<41/10$ 的三种情形。

$0$-端角（引理 6.1）在 `Section6Lemma.lean`。证明全部留 `sorry`。

角的范围：第 6 节的配置是「角精确取到端点」，所以八个角放在闭区间 $[0,\pi]$（`AnglesIcc`），不用第 4 节的
`Reduced`（$[0,\pi)$）。

记号：第 449 行的 $\lambda=\log\sqrt3$ 叫 `lamSix`；第 482 行另有 $\lambda=-u+D/2$，叫 `highTilt`（`Section6Lemma.lean`）。
第 458 行的余项 $h_1(w)$ 叫 `piEndH`，与第 5 节第 437 行的 $h_1=\pi-z$ 无关。

## Lean 的约定值

- `tsum` 对不可和级数取 $0$。`lobachevskyRho` 与 `lobRhoRadial` 的多数陈述在 $0\le\rho\le1$ 上（径向导数在 $0<\rho<1$），
  前者由 $\sum1/n^2$ 控制，后者由几何级数控制，都绝对收敛。$\rho=1$ 时 $\sum\sin(2nt)/n$ 不绝对收敛，`lobRhoRadial 1 t`
  按约定取 $0$，所以径向导数只在 $\rho<1$ 陈述。`lobachevskyRho_pi` 与 `eRho_pi_end_eq` 对一切 $\rho$ 陈述：前者的每项
  $\sin(2n\pi)$ 为 $0$；后者两边都是 $\Lambda_\rho$ 在各角上取值的线性组合，$\Lambda_\rho(\pi)=0$ 对一切 $\rho$ 成立，
  二者都不依赖级数可和。
- `Real.log 0 = 0`：`gDeriv`（`Pairing.lean`）在 $w=\pi$ 处 $\cos(w/2)=0$，`gFun_deriv_shape` 只在 $(0,\pi)$ 上陈述；`piEndH` 的导数带
  $\sin w\ne0$。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set

/-! ### 定义（第 447、449、452、458 行） -/

/-- $\Lambda_+(t)=\max\{\Lambda(t),0\}$（第 447 行）。 -/
noncomputable def lobPlus (t : ℝ) : ℝ := max (lobachevsky t) 0

/-- 径向导数 $\partial_\rho\Lambda_\rho(t)=\frac12\sum_{n\ge1}\rho^{n-1}\sin(2nt)/n$（第 447 行「径向导数」）。求和下标从 $0$ 起，
第 $n$ 项对应原稿的 $n+1$。 -/
noncomputable def lobRhoRadial (ρ t : ℝ) : ℝ :=
  1 / 2 * ∑' n : ℕ, ρ ^ n * Real.sin (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1)

/-- 八个角都在闭区间 $[0,\pi]$ 内（第 445 行「角精确取到端点 $0$ 或 $\pi$」）。 -/
def AnglesIcc (x y : Fin 4 → ℝ) : Prop :=
  (∀ i, x i ∈ Icc 0 π) ∧ (∀ j, y j ∈ Icc 0 π)

/-- $\lambda=\log\sqrt3$（第 449 行）。 -/
noncomputable def lamSix : ℝ := Real.log (Real.sqrt 3)

/-- $Q(s,t)=3\Lambda_+(s)+2\lvert\Lambda(t)\rvert-\lambda t-6\Lambda(w)-3\lambda w+2\pi\lambda$，$w=s+t$（第 452 行）。 -/
noncomputable def piEndQ (s t : ℝ) : ℝ :=
  3 * lobPlus s + 2 * |lobachevsky t| - lamSix * t - 6 * lobachevsky (s + t) - 3 * lamSix * (s + t) +
    2 * π * lamSix

/-- 余项 $h_1(w)=-6\Lambda(w)-3\lambda w+2\pi\lambda$（第 458 行）。 -/
noncomputable def piEndH (w : ℝ) : ℝ := -6 * lobachevsky w - 3 * lamSix * w + 2 * π * lamSix

/-! ### 定义的锚点 -/

/-- 锚点：$\Lambda_+(\pi/6)=A\in(1/2,51/100)$。 -/
theorem lobPlus_pi_div_six : 1 / 2 < lobPlus (π / 6) ∧ lobPlus (π / 6) < 51 / 100 := by
  sorry

/-- 锚点：$\Lambda_+(5\pi/6)=\max\{-A,0\}=0$（钉住与 $0$ 取大）。 -/
theorem lobPlus_five_pi_div_six : lobPlus (5 * π / 6) = 0 := by
  sorry

/-- 锚点：$\partial_\rho\Lambda_\rho(\pi/4)$ 在 $\rho=1/2$ 处为 $\frac12\sum_k(-1)^k\rho^{2k}/(2k+1)=\arctan(1/2)\approx0.463648$。 -/
theorem lobRhoRadial_half_pi_div_four :
    46 / 100 < lobRhoRadial (1 / 2) (π / 4) ∧ lobRhoRadial (1 / 2) (π / 4) < 47 / 100 := by
  sorry

/-- 锚点：$\partial_\rho\Lambda_\rho(3\pi/4)$ 在 $\rho=1/2$ 处为 $-\arctan(1/2)$（$\sin2t<0$，钉住符号）。 -/
theorem lobRhoRadial_half_three_pi_div_four :
    -47 / 100 < lobRhoRadial (1 / 2) (3 * π / 4) ∧ lobRhoRadial (1 / 2) (3 * π / 4) < -46 / 100 := by
  sorry

/-- 见证：`AnglesIcc` 可满足，且与第 449 行的前提相容：$x=(\pi/2,\pi/2,0,\pi)$、$y=(\pi/2,\pi/2,0,0)$，第四行角为 $\pi$，
总角 $3\pi$。 -/
theorem anglesIcc_pi_end_witness :
    AnglesIcc ![π / 2, π / 2, 0, π] ![π / 2, π / 2, 0, 0] ∧ (![π / 2, π / 2, 0, π] : Fin 4 → ℝ) 3 = π ∧
      totalAngle ![π / 2, π / 2, 0, π] ![π / 2, π / 2, 0, 0] = 3 * π := by
  sorry

/-- 锚点：$1/2<\lambda<3/5$（第 456 行「利用 $1/2<\lambda<3/5$」；$\lambda\approx0.549306$）。 -/
theorem lamSix_bounds : 1 / 2 < lamSix ∧ lamSix < 3 / 5 := by
  sorry

/-- 锚点：$Q(\pi/4,\pi/4)=3C+2C-\pi\lambda/4-6\cdot0-3\pi\lambda/2+2\pi\lambda\approx2.721338$。 -/
theorem piEndQ_pi_div_four : 272 / 100 < piEndQ (π / 4) (π / 4) ∧ piEndQ (π / 4) (π / 4) < 273 / 100 := by
  sorry

/-- 锚点：$Q(\pi/6,\pi/6)\approx1.945551$；$s+t=\pi/3$，$\Lambda(w)$ 的系数由此钉住。 -/
theorem piEndQ_pi_div_six : 194 / 100 < piEndQ (π / 6) (π / 6) ∧ piEndQ (π / 6) (π / 6) < 195 / 100 := by
  sorry

/-- 锚点：$Q(\pi/6,5\pi/6)\approx-0.626422$（$w=s+t=\pi$）。$\Lambda(5\pi/6)<0$，排除 $\lvert\Lambda(t)\rvert$ 写成 $\Lambda(t)$。
$\Lambda(\pi/6)>0$，这一点排除不了 $\Lambda_+(s)$ 写成 $\Lambda(s)$，由下一个锚点排除。 -/
theorem piEndQ_pi_div_six_five_pi_div_six :
    -6264229 / 10000000 < piEndQ (π / 6) (5 * π / 6) ∧ piEndQ (π / 6) (5 * π / 6) < -6264216 / 10000000 := by
  sorry

/-- 锚点：$Q(2\pi/3,3\pi/4)\approx-5.331848$。$\Lambda(2\pi/3)<0$ 且 $\Lambda(3\pi/4)<0$，同时排除 $\Lambda_+(s)$ 写成 $\Lambda(s)$
与 $\lvert\Lambda(t)\rvert$ 写成 $\Lambda(t)$。 -/
theorem piEndQ_two_pi_div_three_three_pi_div_four :
    -5331854 / 1000000 < piEndQ (2 * π / 3) (3 * π / 4) ∧ piEndQ (2 * π / 3) (3 * π / 4) < -5331842 / 1000000 := by
  sorry

/-- 锚点：$h_1(3\pi/4)=6C-\pi\lambda/4\approx2.316473$。 -/
theorem piEndH_three_pi_div_four_bounds :
    231 / 100 < piEndH (3 * π / 4) ∧ piEndH (3 * π / 4) < 232 / 100 := by
  sorry

/-! ### 第 447 行：$\Lambda_\rho\le\Lambda_+$

原文：「记 $\Lambda_+(t)=\max\{\Lambda(t),0\}$。对 $0\le\rho\le 1$，因径向导数符号由 $\sin(2t)$ 决定且两端点值为 $0$ 与 $\Lambda(t)$，
恒有 $\Lambda_\rho(t)\le\Lambda_+(t)$。」 -/

/-- 第 447 行「端点值为 $0$」：$\Lambda_0=0$。 -/
theorem lobachevskyRho_zero (t : ℝ) : lobachevskyRho 0 t = 0 := by
  sorry

/-- 第 447 行「径向导数」：$0<\rho<1$ 时 $\rho\mapsto\Lambda_\rho(t)$ 的导数是 `lobRhoRadial ρ t`（逐项求导）。 -/
theorem hasDerivAt_lobachevskyRho_radial {ρ t : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    HasDerivAt (fun r => lobachevskyRho r t) (lobRhoRadial ρ t) ρ := by
  sorry

/-- 第 447 行「径向导数符号由 $\sin(2t)$ 决定」：$\sin2t\ge0$ 时径向导数非负。原稿没有给做法；
$2\rho\,\partial_\rho\Lambda_\rho=\arg(1-\rho e^{2it})^{-1}=\arctan\frac{\rho\sin2t}{1-\rho\cos2t}$，见第 494 行的恒等式。 -/
theorem lobRhoRadial_nonneg {ρ t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hs : 0 ≤ Real.sin (2 * t)) :
    0 ≤ lobRhoRadial ρ t := by
  sorry

/-- 同上，$\sin2t\le0$ 时径向导数非正。 -/
theorem lobRhoRadial_nonpos {ρ t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hs : Real.sin (2 * t) ≤ 0) :
    lobRhoRadial ρ t ≤ 0 := by
  sorry

/-- 常规补全：$\rho\mapsto\Lambda_\rho(t)$ 在 $[0,1]$ 上连续（$M$ 判别法，$\lvert\rho^n\sin(2nt)/n^2\rvert\le1/n^2$），
端点 $\rho=1$ 处的值 $\Lambda(t)$ 才能接上径向导数的单调性。 -/
theorem continuousOn_lobachevskyRho_radial (t : ℝ) :
    ContinuousOn (fun r => lobachevskyRho r t) (Icc 0 1) := by
  sorry

/-- 第 447 行：$0\le\rho\le1$ 时 $\Lambda_\rho(t)\le\Lambda_+(t)$。 -/
theorem lobachevskyRho_le_lobPlus {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (t : ℝ) :
    lobachevskyRho ρ t ≤ lobPlus t := by
  sorry

/-! ### 第 449 至 452 行：第四行角为 $\pi$

原文：「先设第四行角为 $\pi$，余下七角之和为 $2\pi$。取 $\lambda=\log\sqrt3$，在 $E_\rho$ 的配对表达式中每对减去 $\lambda(x_i+y_j)$ 并加回
$3\pi\lambda$，固定列角 $t$ 对三个自由行取上界，再由 $\Lambda$ 的周期性与 $4\Lambda_+(t)-2\Lambda(t)=2|\Lambda(t)|$，得
$E_\rho\le\sup_{s,t}Q(s,t)$」。

第 449 行的配对表达式写得很省。这里写成十二项平均：第四行角为 $\pi$ 时 $\Lambda_\rho(\pi)=0$、$\Lambda(\pi+y_j)=\Lambda(y_j)$，
$E_\rho$ 等于 $\frac1{12}\sum_{i\le3,j\le4}[3\Lambda_\rho(x_i)+4\Lambda_\rho(y_j)-2\Lambda(y_j)-6\Lambda(x_i+y_j)]$；每项减去
$\lambda(3x_i+4y_j)$，十二项的平均是 $\lambda\cdot2\pi$，所以加回 $2\pi\lambda$（mpmath 在随机配置上核过这个恒等式）。
原稿的「加回 $3\pi\lambda$」按四个完美匹配取平均来读：每个匹配的四个配对角和之和是 $S=3\pi$；含第四行角 $\pi$ 的配对
$\Lambda_\rho(\pi)+\Lambda_\rho(y)-2\Lambda(\pi+y)-\lambda(\pi+y)$ 比不含 $\pi$ 的写法多扣 $\lambda\pi$，常数由 $3\pi\lambda$ 变成 $Q$ 里的
$2\pi\lambda$。这是本文件对第 449 行的重建，原稿没有写中间式。 -/

/-- $\Lambda_\rho(\pi)=0$。 -/
theorem lobachevskyRho_pi (ρ : ℝ) : lobachevskyRho ρ π = 0 := by
  sorry

/-- 第 449 行：第四行角为 $\pi$、总角 $3\pi$ 时，$E_\rho$ 的十二项平均写法。 -/
theorem eRho_pi_end_eq (ρ : ℝ) {x y : Fin 4 → ℝ} (hx3 : x 3 = π) (hS : totalAngle x y = 3 * π) :
    eRho ρ x y = 1 / 12 * ∑ i : Fin 3, ∑ j : Fin 4,
      (3 * lobachevskyRho ρ (x i.castSucc) + 4 * lobachevskyRho ρ (y j) - 2 * lobachevsky (y j) -
        6 * lobachevsky (x i.castSucc + y j) - lamSix * (3 * x i.castSucc + 4 * y j)) + 2 * π * lamSix := by
  sorry

/-- 第 449 行：$4\Lambda_+(t)-2\Lambda(t)=2\lvert\Lambda(t)\rvert$。 -/
theorem four_lobPlus_sub (t : ℝ) : 4 * lobPlus t - 2 * lobachevsky t = 2 * |lobachevsky t| := by
  sorry

/-- 第 449 行：十二项中的每一项（加回 $2\pi\lambda$ 后）不超过 $Q(s,t)$，$0\le\rho\le1$。 -/
theorem pi_end_term_le_piEndQ {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (s t : ℝ) :
    3 * lobachevskyRho ρ s + 4 * lobachevskyRho ρ t - 2 * lobachevsky t - 6 * lobachevsky (s + t) -
        lamSix * (3 * s + 4 * t) + 2 * π * lamSix ≤ piEndQ s t := by
  sorry

/-- 第 449 行「$E_\rho\le\sup_{s,t}Q(s,t)$」：十二项的平均不超过某一项，取到的 $(s,t)$ 是某个 $(x_i,y_j)$。 -/
theorem eRho_le_piEndQ {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {x y : Fin 4 → ℝ} (hx3 : x 3 = π)
    (hS : totalAngle x y = 3 * π) :
    ∃ i : Fin 3, ∃ j : Fin 4, eRho ρ x y ≤ piEndQ (x i.castSucc) (y j) := by
  sorry

/-! ### 第 456 行：情形 $0\le s,t\le\pi/2$

原文：「由 $\Lambda\ge 0$ 及 $\Lambda$ 在 $[0,\pi/2]$ 上凹，有 $3\Lambda(s)+2\Lambda(t)\le 3(\Lambda(s)+\Lambda(t))\le 6\Lambda(w/2)$，于是
$Q\le 2\pi\lambda+3(g(w)-\lambda w)$。由第 4 节 $g'$ 先增后减且 $g'(2\pi/3)=\lambda$ 位于减段，$g(w)-\lambda w$ 的最大值必取于 $0$
或 $2\pi/3$，对应上界 $2\pi\lambda$ 与 $3g(2\pi/3)=8A$ 均小于 $41/10$（利用 $1/2<\lambda<3/5$ 与 $A<51/100$）。」 -/

/-- 第 456 行：$\Lambda$ 在 $[0,\pi/2]$ 上凹（$\Lambda''=-\cot$）。 -/
theorem concaveOn_lobachevsky : ConcaveOn ℝ (Icc 0 (π / 2)) lobachevsky := by
  sorry

/-- 第 456 行：$3\Lambda(s)+2\Lambda(t)\le3(\Lambda(s)+\Lambda(t))\le6\Lambda(w/2)$。 -/
theorem three_lob_add_two_lob_le {s t : ℝ} (hs : s ∈ Icc 0 (π / 2)) (ht : t ∈ Icc 0 (π / 2)) :
    3 * lobachevsky s + 2 * lobachevsky t ≤ 3 * (lobachevsky s + lobachevsky t) ∧
      3 * (lobachevsky s + lobachevsky t) ≤ 6 * lobachevsky ((s + t) / 2) := by
  sorry

/-- 第 456 行：$Q\le2\pi\lambda+3(g(w)-\lambda w)$。 -/
theorem piEndQ_le_case_one {s t : ℝ} (hs : s ∈ Icc 0 (π / 2)) (ht : t ∈ Icc 0 (π / 2)) :
    piEndQ s t ≤ 2 * π * lamSix + 3 * (gFun (s + t) - lamSix * (s + t)) := by
  sorry

/-- 第 456 行「由第 4 节 $g'$ 先增后减」（第 290 行：$g''$ 先正后负，变号点在 $\pi/2$ 左侧）。
这一单调性可由 `Pairing.lean` 的 `gDeriv_deriv_sign`（$g''$ 的符号）经导数的符号推出。 -/
theorem gFun_deriv_shape :
    ∃ w₀ ∈ Ioo 0 (π / 2), StrictMonoOn gDeriv (Ioc 0 w₀) ∧ StrictAntiOn gDeriv (Ico w₀ π) := by
  sorry

/-- 第 456 行：$g'(2\pi/3)=\log(8\cdot\frac{\sqrt3}{2}\cdot\frac14)=\log\sqrt3=\lambda$。 -/
theorem gDeriv_two_pi_div_three : gDeriv (2 * π / 3) = lamSix := by
  sorry

/-- 第 456 行：$[0,\pi]$ 上 $g(w)-\lambda w$ 的最大值取于 $0$ 或 $2\pi/3$。原稿第 456 行「$g'(2\pi/3)=\lambda$ 位于减段」使
$g'-\lambda$ 在 $(2\pi/3,\pi)$ 上为负，$g(w)-\lambda w$ 在该段严格递减；右端点 $w=\pi$ 处的值 $-\pi\lambda<0$ 因此不会是最大值。 -/
theorem gFun_sub_le_max {w : ℝ} (hw : w ∈ Icc 0 π) :
    gFun w - lamSix * w ≤ max 0 (gFun (2 * π / 3) - lamSix * (2 * π / 3)) := by
  sorry

/-- 第 456 行：$3g(2\pi/3)=12B=8A$。 -/
theorem three_gFun_two_pi_div_three : 3 * gFun (2 * π / 3) = 8 * lobachevsky (π / 6) := by
  sorry

/-- 第 456 行：$2\pi\lambda<41/10$ 与 $8A<41/10$。 -/
theorem case_one_nums : 2 * π * lamSix < 41 / 10 ∧ 8 * lobachevsky (π / 6) < 41 / 10 := by
  sorry

/-- 第 456 行的结论：$0\le s,t\le\pi/2$ 时 $Q<41/10$。 -/
theorem piEndQ_lt_case_one {s t : ℝ} (hs : s ∈ Icc 0 (π / 2)) (ht : t ∈ Icc 0 (π / 2)) :
    piEndQ s t < 41 / 10 := by
  sorry

/-! ### 第 457 行：情形 $w\ge\pi$

原文：「若 $w\ge\pi$，前三项和至多 $5A$。当 $\pi\le w\le 3\pi/2$ 时 $-\Lambda(w)\le 0$，得 $Q\le 5A-\pi\lambda<41/10$；当
$3\pi/2\le w\le 2\pi$ 时 $-\Lambda(w)\le A$，得 $Q\le 11A-5\pi\lambda/2<41/10$。」 -/

/-- 第 457 行「前三项和至多 $5A$」：$3\Lambda_+(s)+2\lvert\Lambda(t)\rvert-\lambda t\le5A$（$t\ge0$）。 -/
theorem piEndQ_first_terms_le {s t : ℝ} (ht : 0 ≤ t) :
    3 * lobPlus s + 2 * |lobachevsky t| - lamSix * t ≤ 5 * lobachevsky (π / 6) := by
  sorry

/-- 第 457 行：$\pi\le w\le3\pi/2$ 时 $\Lambda(w)\ge0$（周期性与 $[0,\pi/2]$ 上 $\Lambda\ge0$）。 -/
theorem lobachevsky_nonneg_of_mem_pi {w : ℝ} (hw : w ∈ Icc π (3 * π / 2)) : 0 ≤ lobachevsky w := by
  sorry

/-- 第 457 行：$\pi\le w\le3\pi/2$ 时 $Q\le5A-\pi\lambda$。 -/
theorem piEndQ_le_case_two_low {s t : ℝ} (ht : 0 ≤ t) (hw : s + t ∈ Icc π (3 * π / 2)) :
    piEndQ s t ≤ 5 * lobachevsky (π / 6) - π * lamSix := by
  sorry

/-- 第 457 行：$3\pi/2\le w\le2\pi$ 时 $Q\le11A-5\pi\lambda/2$。 -/
theorem piEndQ_le_case_two_high {s t : ℝ} (ht : 0 ≤ t) (hw : s + t ∈ Icc (3 * π / 2) (2 * π)) :
    piEndQ s t ≤ 11 * lobachevsky (π / 6) - 5 * π * lamSix / 2 := by
  sorry

/-- 第 457 行：$5A-\pi\lambda<41/10$、$11A-5\pi\lambda/2<41/10$。 -/
theorem case_two_nums :
    5 * lobachevsky (π / 6) - π * lamSix < 41 / 10 ∧ 11 * lobachevsky (π / 6) - 5 * π * lamSix / 2 < 41 / 10 := by
  sorry

/-! ### 第 458 行：情形 $w\le\pi$ 且 $s,t$ 至少其一大于 $\pi/2$

原文：「必有 $3\Lambda_+(s)+2|\Lambda(t)|-\lambda t\le 3A$（$s\ge\pi/2$ 时 $\Lambda_+(s)=0$；$t\ge 2\pi/3$ 时 $\lambda t\ge\pi/3>2A$；
$\pi/2\le t\le 2\pi/3$ 时 $2|\Lambda(t)|\le 2(t-\pi/2)\log 2\le(t/2)\log 2<\lambda t$）。余项 $h_1(w)=-6\Lambda(w)-3\lambda w+2\pi\lambda$ 在
$[\pi/2,\pi]$ 上凹，且 $h_1'(3\pi/4)=3(\log 2-\lambda)>0$、$h_1'(5\pi/6)=-3\lambda<0$。用 $3\pi/4$ 处切线控制得
$h_1(w)\le 6C-(\pi/4)\log(3/2)<6C-\pi/12$，故 $Q\le 3A+6C-\pi/12<41/10$。」

「用 $3\pi/4$ 处切线控制」：两点导数异号说明凹函数 $h_1$ 的最大点落在 $[3\pi/4,5\pi/6]$，切线在这一段的右端
$5\pi/6$ 处取值 $h_1(3\pi/4)+3(\log2-\lambda)\pi/12=6C-(\pi/4)\log(3/2)$。若在整个 $[\pi/2,\pi]$ 上用切线，右端 $w=\pi$ 处为
$6C-(\pi/4)\log(9/8)\approx2.655$，推不出 $41/10$。原稿没写「最大点落在 $[3\pi/4,5\pi/6]$」这一步，与第 4 节第 290 行同一做法，
这里补成 `piEndH_le_mid`。 -/

/-- 第 458 行：$s\ge\pi/2$（且 $s\le\pi$）时 $\Lambda_+(s)=0$。 -/
theorem lobPlus_eq_zero_of_mem {s : ℝ} (hs : s ∈ Icc (π / 2) π) : lobPlus s = 0 := by
  sorry

/-- 第 458 行：$t\ge2\pi/3$ 时 $\lambda t\ge\pi/3>2A$。 -/
theorem lam_mul_ge_of_ge {t : ℝ} (ht : 2 * π / 3 ≤ t) :
    π / 3 ≤ lamSix * t ∧ 2 * lobachevsky (π / 6) < π / 3 := by
  sorry

/-- 第 458 行：$\pi/2\le t\le2\pi/3$ 时 $2\lvert\Lambda(t)\rvert\le2(t-\pi/2)\log2\le(t/2)\log2<\lambda t$。 -/
theorem abs_lob_chain {t : ℝ} (ht : t ∈ Icc (π / 2) (2 * π / 3)) :
    2 * |lobachevsky t| ≤ 2 * (t - π / 2) * Real.log 2 ∧
      2 * (t - π / 2) * Real.log 2 ≤ t / 2 * Real.log 2 ∧ t / 2 * Real.log 2 < lamSix * t := by
  sorry

/-- 第 458 行：$w\le\pi$ 且 $s,t$ 至少其一大于 $\pi/2$ 时，$3\Lambda_+(s)+2\lvert\Lambda(t)\rvert-\lambda t\le3A$。 -/
theorem case_three_first_terms_le {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) (hw : s + t ≤ π)
    (hbig : π / 2 < s ∨ π / 2 < t) :
    3 * lobPlus s + 2 * |lobachevsky t| - lamSix * t ≤ 3 * lobachevsky (π / 6) := by
  sorry

/-- 第 458 行：$h_1$ 在 $[\pi/2,\pi]$ 上凹（$\Lambda$ 在那里凸）。 -/
theorem concaveOn_piEndH : ConcaveOn ℝ (Icc (π / 2) π) piEndH := by
  sorry

/-- $h_1$ 的导数 $6\log\lvert2\sin w\rvert-3\lambda$，前提 $\sin w\ne0$。 -/
theorem hasDerivAt_piEndH {w : ℝ} (hw : Real.sin w ≠ 0) :
    HasDerivAt piEndH (6 * Real.log |2 * Real.sin w| - 3 * lamSix) w := by
  sorry

/-- 第 458 行：$h_1'(3\pi/4)=3(\log2-\lambda)>0$、$h_1'(5\pi/6)=-3\lambda<0$。 -/
theorem piEndH_deriv_values :
    6 * Real.log |2 * Real.sin (3 * π / 4)| - 3 * lamSix = 3 * (Real.log 2 - lamSix) ∧
      0 < 3 * (Real.log 2 - lamSix) ∧
      6 * Real.log |2 * Real.sin (5 * π / 6)| - 3 * lamSix = -3 * lamSix ∧ -3 * lamSix < 0 := by
  sorry

/-- 第 458 行（原稿省略的一步）：凹函数 $h_1$ 在 $[\pi/2,\pi]$ 上的值不超过它在 $[3\pi/4,5\pi/6]$ 上的某个值。 -/
theorem piEndH_le_mid {w : ℝ} (hw : w ∈ Icc (π / 2) π) :
    ∃ v ∈ Icc (3 * π / 4) (5 * π / 6), piEndH w ≤ piEndH v := by
  sorry

/-- 第 458 行「用 $3\pi/4$ 处切线控制」：$[3\pi/4,5\pi/6]$ 上 $h_1(v)\le h_1(3\pi/4)+3(\log2-\lambda)(v-3\pi/4)$。 -/
theorem piEndH_le_tangent {v : ℝ} (hv : v ∈ Icc (3 * π / 4) (5 * π / 6)) :
    piEndH v ≤ piEndH (3 * π / 4) + 3 * (Real.log 2 - lamSix) * (v - 3 * π / 4) := by
  sorry

/-- $h_1(3\pi/4)=6C-\pi\lambda/4$。 -/
theorem piEndH_three_pi_div_four : piEndH (3 * π / 4) = 6 * lobachevsky (π / 4) - π * lamSix / 4 := by
  sorry

/-- 切线在 $5\pi/6$ 处的值：$h_1(3\pi/4)+3(\log2-\lambda)\cdot\pi/12=6C-(\pi/4)\log(3/2)$（$\log2-2\lambda=\log(2/3)$）。 -/
theorem tangent_at_five_pi_div_six :
    piEndH (3 * π / 4) + 3 * (Real.log 2 - lamSix) * (π / 12) =
      6 * lobachevsky (π / 4) - π / 4 * Real.log (3 / 2) := by
  sorry

/-- 第 458 行：$[\pi/2,\pi]$ 上 $h_1(w)\le6C-(\pi/4)\log(3/2)<6C-\pi/12$（真最大值约 $2.331295$）。 -/
theorem piEndH_le {w : ℝ} (hw : w ∈ Icc (π / 2) π) :
    piEndH w ≤ 6 * lobachevsky (π / 4) - π / 4 * Real.log (3 / 2) ∧
      6 * lobachevsky (π / 4) - π / 4 * Real.log (3 / 2) < 6 * lobachevsky (π / 4) - π / 12 := by
  sorry

/-- 第 458 行：$3A+6C-\pi/12<41/10$（约 $4.0085$）。 -/
theorem case_three_num : 3 * lobachevsky (π / 6) + 6 * lobachevsky (π / 4) - π / 12 < 41 / 10 := by
  sorry

/-- 第 458 行的结论：$w\le\pi$ 且 $s,t$ 至少其一大于 $\pi/2$ 时 $Q<41/10$（这一区域的网格最大值约 $3.3204$）。 -/
theorem piEndQ_lt_case_three {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) (hw : s + t ≤ π)
    (hbig : π / 2 < s ∨ π / 2 < t) : piEndQ s t < 41 / 10 := by
  sorry

/-! ### 第 455 行：$Q<41/10$ 与 $\pi$-端角的结论 -/

/-- 第 455 行「下证 $Q<41/10$（与 $\rho$ 无关）」：三种情形覆盖 $[0,\pi]^2$（网格最大值约 $3.4514$）。 -/
theorem piEndQ_lt {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) : piEndQ s t < 41 / 10 := by
  sorry

/-- 常规补全：$E_\rho$ 对两组角各自的置换不变。 -/
theorem eRho_perm (ρ : ℝ) (x y : Fin 4 → ℝ) (σ τ : Equiv.Perm (Fin 4)) :
    eRho ρ (x ∘ σ) (y ∘ τ) = eRho ρ x y := by
  sorry

/-- 常规补全：$E_\rho$ 对行、列互换不变。 -/
theorem eRho_swap (ρ : ℝ) (x y : Fin 4 → ℝ) : eRho ρ y x = eRho ρ x y := by
  sorry

/-- 第 449 至 458 行合起来：第四行角为 $\pi$ 时 $E_\rho<41/10$，$0\le\rho\le1$。 -/
theorem eRho_lt_of_row_pi {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {x y : Fin 4 → ℝ} (hxy : AnglesIcc x y)
    (hx3 : x 3 = π) (hS : totalAngle x y = 3 * π) : eRho ρ x y < 41 / 10 := by
  sorry

/-- 第 575 行引用的形式「精确的 $\pi$-端角配置满足 $E_\rho<41/10$」：任一角为 $\pi$ 时由置换与行列互换归到第四行。 -/
theorem eRho_lt_of_pi_end {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {x y : Fin 4 → ℝ} (hxy : AnglesIcc x y)
    (hpi : (∃ i, x i = π) ∨ (∃ j, y j = π)) (hS : totalAngle x y = 3 * π) : eRho ρ x y < 41 / 10 := by
  sorry

end LinearVolumeBound
